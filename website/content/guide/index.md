# Guide

<span class="dt-eyebrow">For protocol designers and reviewers</span>

This guide is for people who **use** Dovetail: to check an existing certified
protocol, to model and prove a new one, or to judge what a reported result
actually establishes. It assumes general familiarity with protocols and some
exposure to Lean, but not with the library's internals.

Read the pages in order the first time:

1. [Installation](installation.md): the pinned toolchain and dependencies.
2. [Quickstart](quickstart.md): check a certified protocol and read its report.
3. [Core concepts](concepts.md): the vocabulary used everywhere else.
4. [Writing a protocol](writing-a-protocol.md): the authoring path from model to manifest.
5. [What a result means](trust-and-scope.md): the boundary between what is proved
   and what remains an assumption.

!!! note "User guide or developer documentation?"
    The **Guide** and **Reference** tabs explain how to use Dovetail. The
    **[Developers](../developers/README.md)** tab is the library's internal
    documentation: formal definitions, domain developments, audits and
    contribution workflow. Developer pages are marked with a badge. Guide pages
    link to them when you need the full mathematical detail.
