from setuptools import Extension, setup
from setuptools.command.build_ext import build_ext


class BuildExt(build_ext):
    def build_extensions(self):
        self.compiler.src_extensions.append(".S")
        super().build_extensions()


setup(
    ext_modules=[
        Extension(
            "vjson._vjson",
            # Every assembly file is guarded by its architecture, so the compiler
            # picks the right one, also in universal macOS and cross builds.
            sources=[
                "python/vjson/_vjson.c",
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
