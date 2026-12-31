#!/bin/sh
# Builds the compiler of cc/ into bin/vagabond. 10 seconds.
# Usage: ./compilers.sh          all of it
#        ./compilers.sh quick    without the precompiled runtime code: builds in half the time, but then takes longer
#                                for every program. For trying a change to the compiler
# The compiler is written in its own C++, so it takes one to build one: $FTLC, an installed ftlc, or the release of FTLC
# that cc/ comes from, which this gets from GitHub and checks against cc/checksums.txt. FTLC=g++ works, too, in two minutes.
set -e
cd "$(dirname "$0")"; top=$PWD; b=$top/build/cc; mkdir -p bin "$b/gen"
release=$(sed -n 's/.*ftlc_public_version = "\([^"]*\)".*/\1/p' cc/src/version.h)
seed=${FTLC:-$HOME/.ftlc/bin/ftlc}
if ! command -v "$seed" > /dev/null; then
  seed=$b/ftlc-$release
  if [ ! -x "$seed" ]; then
    echo "getting ftlc $release" >&2
    curl -fsSL -o "$seed.part" "https://github.com/rysana-os/ftlc/releases/download/$release/ftlc-x64-linux"
    grep -q "^$(sha256sum "$seed.part" | cut -d ' ' -f 1)  ftlc-x64-linux\$" cc/checksums.txt || { echo "ftlc $release is not the file that cc/checksums.txt names" >&2; exit 1; }
    chmod +x "$seed.part"; mv "$seed.part" "$seed"
  fi
fi
cd cc; x64="-DFTL_ARCH_X64 -DFTL_OS_LINUX" flags="-std=c++23 -O3 -w" memo=
case $seed in *g++*|*clang*) flags="-std=c++23 -O0 -w";; esac
make() { "$1" $flags $x64 $memo -DFTLC_PLUGINS -Isrc -Iplugins -I"$b/gen" src/unity.cpp -static -o "$2"; } # the compiler to build with, output
"$seed" $flags src/tools/mkembed.cpp -o "$b/mkembed"
"$b/mkembed" src "$b/gen" x64-linux
"$seed" $flags $x64 -Isrc -I"$b/gen" src/tools/mkimage.cpp -o "$b/mkimage"; "$b/mkimage" "$b/gen/libimage.bin" "$b/gen/libimage_embed.cpp"
make "$seed" "$b/stage1"
if [ "$1" = quick ]; then cp "$b/stage1" "$top/bin/vagabond.new"; mv "$top/bin/vagabond.new" "$top/bin/vagabond"; exit; fi

# Compiling src/tools/train records the code of the runtime library. The compiler carries it, so that it need not compile
# the same functions again for every program. Only when src/ has changed.
if ! grep -qs "rtmemo_digest\[\] = \"$(cut -d '"' -f 2 "$b/gen/ftlc_src_digest.h")\"" "$b/gen/rtmemo.inc"; then
  rm -rf "$b/rtmemo"; mkdir -p "$b/rtmemo"; n=0; cd "$b/rtmemo"
  for f in "$top"/cc/src/tools/train/*.c "$top"/cc/src/tools/train/*.cpp; do for o in -O0 -O3; do
    n=$((n + 1)); mkdir $n; FTLC_RTMEMO_RECORD=$PWD/$n FTLC_NOCACHE=1 "$b/stage1" $o "$f" -o /dev/null
  done; done
  cd "$top/cc"; "$b/mkembed" --rtmemo "$b/rtmemo" "$b/gen"
fi
flags="-std=c++23 -O3 -w"
memo=-DFTLC_RTMEMO_IMAGE=$(sha256sum "$b/gen/rtmemo.inc" | cut -c1-64)
make "$b/stage1" "$top/bin/vagabond.new"; mv "$top/bin/vagabond.new" "$top/bin/vagabond"
