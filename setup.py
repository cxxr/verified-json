import sys

from setuptools import Extension, setup
from setuptools.command.build_ext import build_ext


class BuildExt(build_ext):
    def finalize_options(self):
        # MSVC cannot assemble the GNU syntax sources.
        if sys.platform == "win32" and self.compiler is None:
            self.compiler = "mingw32"
        super().finalize_options()

    def build_extensions(self):
        # Setuptools lowercases source names on Windows before checking them.
        self.compiler.src_extensions += [".S", ".s"]
        super().build_extensions()


setup(
    ext_modules=[
        Extension(
            "verified_json._verified_json",
            # Every assembly file is guarded by its architecture, so the compiler
            # picks the right one, also in universal macOS and cross builds.
            sources=[
                "python/verified_json/_verified_json.c",
                "src/dispatch.c",
                "asm/aarch64.S",
                "asm/armv7.S",
                "asm/i686.S",
                "asm/x86_64.S",
            ],
            include_dirs=["include"],
            depends=["include/vjson.h"],
            extra_compile_args=["-fvisibility=hidden"],
        )
    ],
    cmdclass={"build_ext": BuildExt},
)
