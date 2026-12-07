Parser modules of [L4YAML](https://github.com/nasa-jpl/L4YAML) at commit
`d5cf364dd623863b4c4ccae06bb6753e2c12df72`, copied unmodified under the Apache-2.0
license in `LICENSE`. Only the modules needed by `L4YAML.Parser.Composition` are included.

Copied rather than required because L4YAML depends on doc-gen4, which makes every
executable linking it compile SQLite. Switch back to a `[[require]]` once that
dependency is optional upstream.
