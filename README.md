# @ink/raising-javascript

Source capture and partial raising into the Ink web-language representation.

This is a development implementation. Full ECMAScript/TypeScript semantics, HTML/CSS browser execution, arbitrary React/Three.js projects, source correspondence, complete target/standards conformance and performance remain unfinished. Publication is not a completion claim.

Install from this public Git repository:

```sh
npm install git+https://github.com/siliconjungle/ink-raising-javascript.git
```

Internal Ink dependencies use exact 40-character public Git commit pins. An npm registry release is not implied. The package includes its own source and license; no private workspace runtime directory is required.

Run the package boundary check with `npm test`. Use an independently installed Ink compiler executable when calling admission/lowering APIs.
