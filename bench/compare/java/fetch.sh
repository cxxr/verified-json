# Fetch the release of every Java parser.
mkdir -p java/lib && cd java/lib
get() { [ -f "$(basename "$1")" ] || curl -fsSLO "https://repo1.maven.org/maven2/$1"; }
get com/alibaba/fastjson2/fastjson2/2.0.66/fastjson2-2.0.66.jar
get com/fasterxml/jackson/core/jackson-annotations/2.23/jackson-annotations-2.23.jar
get com/fasterxml/jackson/core/jackson-core/2.23.1/jackson-core-2.23.1.jar
get com/fasterxml/jackson/core/jackson-databind/2.23.1/jackson-databind-2.23.1.jar
get com/google/code/gson/gson/2.15.0/gson-2.15.0.jar
get net/minidev/accessors-smart/2.6.1/accessors-smart-2.6.1.jar
get net/minidev/json-smart/2.6.1/json-smart-2.6.1.jar
get org/json/json/20261213/json-20261213.jar
get org/ow2/asm/asm/9.11.1/asm-9.11.1.jar
sha256sum -c /repo/bench/compare/java/libraries.sha256
