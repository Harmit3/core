//! Canonical Mersenne31 arithmetic; checked against Lean-generated vectors.
pub const P: u64 = (1 << 31) - 1;
pub fn add(a: u32, b: u32) -> u32 {
    ((u64::from(a) + u64::from(b)) % P) as u32
}
pub fn sub(a: u32, b: u32) -> u32 {
    ((u64::from(a) % P + P - u64::from(b) % P) % P) as u32
}
pub fn mul(a: u32, b: u32) -> u32 {
    ((u64::from(a) * u64::from(b)) % P) as u32
}
pub fn fast_reduce(x: u64) -> u32 {
    let y = (x & P) + (x >> 31);
    (if y < P {
        y
    } else if y < 2 * P {
        y - P
    } else {
        y % P
    }) as u32
}
pub fn fast_mul(a: u32, b: u32) -> u32 {
    fast_reduce(u64::from(a) * u64::from(b))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn field(line: &str, key: &str) -> u32 {
        let needle = format!("\"{key}\": ");
        let rest = line.split_once(&needle).expect("missing field").1;
        rest.split(|c: char| !c.is_ascii_digit())
            .next()
            .unwrap()
            .parse()
            .unwrap()
    }
    #[test]
    fn matches_lean_vectors() {
        let data = include_str!("../../../vectors/mersenne31_vectors.json");
        let mut count = 0;
        for line in data
            .lines()
            .filter(|line| line.trim_start().starts_with("{\"a\":"))
        {
            let a = field(line, "a");
            let b = field(line, "b");
            assert_eq!(add(a, b), field(line, "add"));
            assert_eq!(sub(a, b), field(line, "sub"));
            assert_eq!(mul(a, b), field(line, "mul"));
            assert_eq!(fast_mul(a, b), field(line, "fast_mul"));
            count += 1;
        }
        assert_eq!(count, 12);
    }
    #[test]
    fn reduction_boundaries() {
        for x in [0, 1, P - 1, P, P + 1, P * P - 1, P * P, u64::MAX] {
            assert_eq!(u64::from(fast_reduce(x)), x % P);
        }
    }
}
