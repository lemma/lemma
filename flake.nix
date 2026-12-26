{
  description = "Lemma dev shell";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    # Charon and Aeneas translate engine/verification/extraction to Lean (engine/verification/VERIFIED.md). The input keeps
    # its own pins: following our nixpkgs would rebuild both tools from source.
    aeneas.url = "github:AeneasVerif/aeneas/2e3d4488280bb8a95411db81019a7854a784861f";
  };

  outputs =
    { nixpkgs, rust-overlay, aeneas, ... }:
    let
      systems = [
        "aarch64-darwin"
        "aarch64-linux"
        "x86_64-darwin"
        "x86_64-linux"
      ];
      forSystems = nixpkgs.lib.genAttrs systems;
    in
    {
      devShells = forSystems (
        system:
        let
          pkgs = import nixpkgs {
            inherit system;
            overlays = [ rust-overlay.overlays.default ];
          };
          rustToolchain = pkgs.rust-bin.fromRustupToolchainFile ./rust-toolchain.toml;
          rustNightly = pkgs.rust-bin.nightly.latest.default.override {
            extensions = [ "llvm-tools-preview" ];
          };
        in
        {
          default = pkgs.mkShell {
            packages = [
              rustToolchain
              rustNightly
              pkgs.rustup
              pkgs.cargo-nextest
              pkgs.cargo-deny
              pkgs.cargo-fuzz
              pkgs.cargo-llvm-cov
              pkgs.wasm-pack
              pkgs.tree-sitter
              pkgs.nodejs_24
              pkgs.beamPackages.elixir
              pkgs.beamPackages.hex
              pkgs.beamPackages.rebar3
              pkgs.python3
              # Lean 4 and Lake for the verified core (engine/verification/lean). elan installs the
              # version pinned in engine/verification/lean/lean-toolchain, as rustup does for
              # rust-toolchain.toml; Aeneas pins its Lean library to that version.
              pkgs.elan
              pkgs.curl
              # Charon (Rust to LLBC) and Aeneas (LLBC to Lean) for engine/verification/lean.
              aeneas.packages.${system}.aeneas
              aeneas.packages.${system}.charon
              pkgs.git
              pkgs.pkg-config
            ]
            # Sampling profiler (Firefox Profiler UI); nixpkgs has no x86_64-darwin build.
            ++ pkgs.lib.optionals (pkgs.lib.meta.availableOn pkgs.stdenv.hostPlatform pkgs.samply) [
              pkgs.samply
            ]
            ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isDarwin [ pkgs.libiconv ];

            # Force rustup to use the Nix-linked toolchains; do not download from rustup.rs.
            RUSTUP_TOOLCHAIN = "lemma";

            shellHook = ''
              export LC_ALL=en_US.UTF-8
              _lemma_cache="''${XDG_CACHE_HOME:-$HOME/.cache}"
              # Keep cargo plugins off ~/.cargo/bin (host cargo-deny etc.).
              export CARGO_HOME="$_lemma_cache/lemma-cargo"
              # `cargo install` still targets ~/.cargo/bin (on the user's PATH).
              export CARGO_INSTALL_ROOT="$HOME/.cargo"
              export RUSTUP_HOME="$_lemma_cache/lemma-rustup"
              mkdir -p "$CARGO_HOME" "$RUSTUP_HOME"
              unset _lemma_cache
              rustup toolchain link lemma "${rustToolchain}" >/dev/null
              # rustup reserves the name "nightly"; link as lemma-nightly for `rustup run`.
              rustup toolchain link lemma-nightly "${rustNightly}" >/dev/null
              rustup default lemma >/dev/null
            '';
          };
        }
      );

      formatter = forSystems (system: nixpkgs.legacyPackages.${system}.nixpkgs-fmt);
    };
}
