(spec_header
  "spec" @context
  name: (logical_name) @name) @item

(book_header
  "book" @context
  name: (logical_name) @name) @item

(data_header
  "data" @context
  name: (data_path) @name) @item

(rule_header
  "rule" @context
  name: (identifier) @name) @item

(meta_header
  "meta" @context
  name: (identifier) @name) @item
