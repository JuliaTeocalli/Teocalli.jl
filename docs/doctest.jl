# SPDX-License-Identifier: GPL-3.0-or-later
# Runs only the doctests of the manual and of the docstrings, without building the site:
#
#     julia --project=docs docs/doctest.jl
#
# The doctests are part of `docs/make.jl` as well; this is the quick form, for the test suite and for a change that touches an example.
ENV["TEOCALLI_DOCTEST_ONLY"] = "true"
include(joinpath(@__DIR__, "make.jl"))
