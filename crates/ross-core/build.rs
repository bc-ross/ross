use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::PathBuf,
};

fn main() {
    let path = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap())
        .join("../../catalog/2026-27/courses.json");
    println!("cargo:rerun-if-changed={}", path.display());
    let data: serde_json::Value = serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
    assert_eq!(data["edition"], "2026-2027");
    let categories = [
        "AE", "F", "HI", "MR", "NW", "PI", "PC", "GP", "OC", "SM", "VC", "WP", "WC",
    ];
    let mut pools: BTreeMap<&str, BTreeSet<&str>> =
        categories.iter().map(|&c| (c, BTreeSet::new())).collect();
    let mut seen = BTreeSet::new();
    for course in data["courses"].as_array().unwrap() {
        let code = course["code"].as_str().unwrap();
        assert!(seen.insert(code), "Duplicate authoritative course: {code}");
        for membership in course["geneds"].as_array().unwrap() {
            let category = membership["category"].as_str().unwrap();
            assert!(
                pools
                    .get_mut(category)
                    .unwrap_or_else(|| panic!("Unknown gened category {category}"))
                    .insert(code),
                "Duplicate membership {code}/{category}"
            );
        }
    }
    let mut output = String::from(
        "pub fn pool(category: &str) -> Option<&'static [&'static str]> { match category {\n",
    );
    for (category, codes) in pools {
        output.push_str(&format!("{category:?} => Some(&["));
        for code in codes {
            output.push_str(&format!("{code:?},"));
        }
        output.push_str("]),\n");
    }
    output.push_str("_ => None, } }\n");
    fs::write(
        PathBuf::from(env::var("OUT_DIR").unwrap()).join("gened_pools.rs"),
        output,
    )
    .unwrap();
}
