//! Edit-distance typo hints for the input names on an import.

/// Levenshtein distance between two strings.
fn levenshtein(left: &str, right: &str) -> usize {
    let left_chars: Vec<char> = left.chars().collect();
    let right_chars: Vec<char> = right.chars().collect();
    let (left_len, right_len) = (left_chars.len(), right_chars.len());
    if left_len == 0 {
        return right_len;
    }
    if right_len == 0 {
        return left_len;
    }
    let mut previous: Vec<usize> = (0..=right_len).collect();
    let mut current = vec![0; right_len + 1];
    for (i, left_char) in left_chars.iter().enumerate() {
        current[0] = i + 1;
        for (j, right_char) in right_chars.iter().enumerate() {
            let substitution = usize::from(left_char != right_char);
            current[j + 1] = (previous[j + 1] + 1)
                .min(current[j] + 1)
                .min(previous[j] + substitution);
        }
        std::mem::swap(&mut previous, &mut current);
    }
    previous[right_len]
}

/// Suggest a name only when it is the unique nearest declared input.
/// The parser already canonicalizes logical names.
pub(crate) fn closest_name<'a>(
    needed: &str,
    candidates: impl Iterator<Item = &'a str>,
) -> Option<&'a str> {
    let len = needed.chars().count();
    let mut best = if len <= 3 { 2 } else { 3 };
    let mut suggestion = None;
    for candidate in candidates {
        if len.abs_diff(candidate.chars().count()) > best {
            continue;
        }
        let distance = levenshtein(needed, candidate);
        if distance < best {
            best = distance;
            suggestion = Some(candidate);
        } else if distance == best {
            suggestion = None;
        }
    }
    suggestion
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ambiguous_input_has_no_hint() {
        assert_eq!(
            closest_name("taxe", ["tax", "rate", "take"].into_iter()),
            None
        );
    }
}
