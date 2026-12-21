//! bench PARSER time|probe FILE...
use std::hint::black_box;
use std::time::{Duration, Instant};

fn parser(name: &str) -> (&'static str, fn(&[u8]) -> bool) {
    match name {
        "serde_json" => ("1.0.157", |src| black_box(serde_json::from_slice::<serde_json::Value>(src)).is_ok()),
        // It changes its input, so it needs a copy.
        "simd-json" => ("0.19.0", |src| black_box(simd_json::to_owned_value(&mut src.to_vec())).is_ok()),
        "sonic-rs" => ("0.5.12", |src| black_box(sonic_rs::from_slice::<sonic_rs::Value>(src)).is_ok()),
        _ => panic!("no parser {name}"),
    }
}

/// Median time of one call in nanoseconds, over batches of at least 20 ms.
fn measure(parse: fn(&[u8]) -> bool, src: &[u8]) -> f64 {
    let batch = |calls: u64| {
        let start = Instant::now();
        for _ in 0..calls {
            assert!(parse(black_box(src)));
        }
        start.elapsed().as_nanos() as f64 / calls as f64
    };
    let start = Instant::now();
    let mut once = f64::MAX;
    while start.elapsed() < Duration::from_millis(300) {
        once = batch(1);
    }
    let calls = (20e6 / once.min(batch(1)).min(batch(1))) as u64 + 1;
    let mut times: Vec<f64> = (0..25).map(|_| batch(calls)).collect();
    times.sort_by(f64::total_cmp);
    times[12]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (version, parse) = parser(&args[1]);
    for file in &args[3..] {
        let src = std::fs::read(file).unwrap();
        let ok = parse(&src);
        let result = match (args[2].as_str(), ok) {
            ("time", true) => measure(parse, &src).to_string(),
            ("time", false) => panic!("{} rejects {file}", args[1]),
            (_, true) => "accepts".into(),
            _ => "rejects".into(),
        };
        println!("native\t{}\t{version}\t{}\t{}\t{result}", args[1], file.rsplit('/').next().unwrap(), src.len());
    }
}
