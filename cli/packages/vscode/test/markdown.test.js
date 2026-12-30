const assert = require('node:assert/strict');
const test = require('node:test');
const { ReadmeProcessor } = require('@vscode/vsce/out/package');
const manifest = require('../package.json');

async function processReadme(markdown, options) {
    const processor = new ReadmeProcessor(manifest, options);
    const file = await processor.processFile({ contents: Buffer.from(markdown) });
    return file.contents.toString();
}

test('Markdown preserves HTTPS images and escaped SVG text', async () => {
    const source = '![Lemma](https://lemma.info/logo.png) and `<svg/>`';
    assert.equal(await processReadme(source), source);
});

test('Image validation reports the first unsafe source in document order', async () => {
    await assert.rejects(
        processReadme('<div><img src="https://lemma.info/logo.png"><img src="http://lemma.info/logo.png"></div><img>'),
        { message: 'Images in README.md must come from an HTTPS source: http://lemma.info/logo.png' }
    );
    await assert.rejects(processReadme('<img>'), {
        message: 'Images in README.md must have a source.',
    });
    await assert.rejects(processReadme('<img src="https://lemma.info/logo.svg">'), {
        message: 'SVGs are restricted in README.md; please use other file image formats, such as PNG: https://lemma.info/logo.svg',
    });
});

test('Inline SVG is rejected independently of link rewriting', async () => {
    for (const markup of ['<svg></svg>', '<template><SVG/></template>']) {
        await assert.rejects(processReadme(markup, { rewriteRelativeLinks: false }), {
            message: 'SVG tags are not allowed in README.md.',
        });
    }
});
