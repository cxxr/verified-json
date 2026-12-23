#!/bin/sh
# Turn the unsigned files from the release workflow into the zip that Maven Central takes:
#   java/sign.sh verified-json-0.1.0-maven-unsigned.tar.gz
# Uses the default GPG key, or the one named in GPG_KEY.
set -eu

input=$1
output=${input%-maven-unsigned.tar.gz}-maven.zip
[ "$output" != "$input-maven.zip" ] || { echo "expected a *-maven-unsigned.tar.gz file" >&2; exit 1; }
case $output in /*) ;; *) output=$PWD/$output ;; esac
[ ! -e "$output" ] || { echo "$output exists already" >&2; exit 1; }

folder=$(mktemp -d "${TMPDIR:-/tmp}/verified-json-maven.XXXXXX")
trap 'rm -rf "$folder"' EXIT
tar -xzf "$input" -C "$folder"

for file in "$folder"/me/seancassidy/verified-json/*/verified-json-*; do
  gpg ${GPG_KEY:+--local-user "$GPG_KEY"} --armor --detach-sign "$file"
  gpg --quiet --verify "$file.asc" "$file"
  for hash in md5 sha1; do
    openssl dgst -"$hash" -r "$file" | cut -d ' ' -f 1 > "$file.$hash"
  done
done
(cd "$folder" && zip -qr "$output" me)
echo "$output"
