# Fetch the documents, and write one small one and the inputs that parsers disagree about.
from=https://raw.githubusercontent.com/simdjson/simdjson-data/4197c425e857f0ec38e89822fdd0bd9ea21f4daf/jsonexamples
cd docs
[ -f canada.json ] || for file in github_events twitter citm_catalog canada; do curl -fsSL -o $file.json $from/$file.json; done
# What the benchmark of rattle-json-parser parses.
awk 'BEGIN { printf "{\"id\":12345,\"name\":\"rattle-json\",\"enabled\":true,\"values\":["; for (i = 0; i < 50; i++) printf "%s{\"index\":%d,\"text\":\"value-%d\"}", i ? "," : "", i, i; printf "]}" }' > small.json
sha256sum -c /repo/bench/compare/documents.sha256
cd ../probes
printf '{"admin":false,"admin":true}' > repeated-key
printf '"\\ud800"' > lone-surrogate
printf '"\377"' > invalid-utf8
printf '[1,]' > trailing-comma
printf '[NaN]' > nan
printf '[1e400]' > too-large
awk 'BEGIN { for (i = 0; i < 100000; i++) printf "["; for (i = 0; i < 100000; i++) printf "]" }' > deep
