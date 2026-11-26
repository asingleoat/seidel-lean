{
  description = "Lean formalization of Seidel's randomized incremental triangulation algorithm";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/0dc498bfe49baeb18b0f9891e800b53bb2603193";

  outputs = { nixpkgs, ... }:
    let
      # Barish's final-stage proofs use this exact Lean release.
      leanVersion = "4.35.0-rc2";
      assets = {
        aarch64-darwin = {
          name = "darwin_aarch64";
          hash = "sha256-5yHPMGcdODD6YSDHsaTmsiYkZQzh1hjAyiikiJ9e8yQ=";
        };
        x86_64-darwin = {
          name = "darwin";
          hash = "sha256-ULDhfatbobWxfF7MW3Ug/+DytU7YcukvriwYeh1FIYs=";
        };
        aarch64-linux = {
          name = "linux_aarch64";
          hash = "sha256-twKsoeC8602QKuHSafUU3FcRldn2kSWQ96gcmDv0UyQ=";
        };
        x86_64-linux = {
          name = "linux";
          hash = "sha256-tn0OC6lZ/HThhvG0SuvKMtbstqKPjpoCn8Tp9zOYoEk=";
        };
      };
    in {
      devShells = builtins.mapAttrs (system: asset:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          lean = pkgs.stdenvNoCC.mkDerivation {
            pname = "lean4-bin";
            version = leanVersion;
            src = pkgs.fetchurl {
              url = "https://github.com/leanprover/lean4/releases/download/v${leanVersion}/lean-${leanVersion}-${asset.name}.tar.zst";
              inherit (asset) hash;
            };
            dontUnpack = true;
            nativeBuildInputs = [ pkgs.zstd ] ++ pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.autoPatchelfHook ];
            buildInputs = pkgs.lib.optionals pkgs.stdenv.isLinux [
              pkgs.stdenv.cc.cc.lib pkgs.zlib pkgs.gmp pkgs.libuv
            ];
            dontFixup = pkgs.stdenv.isDarwin;
            dontStrip = true;
            installPhase = ''
              mkdir -p "$out"
              tar --use-compress-program=zstd -xf "$src" --strip-components=1 -C "$out"
            '';
          };
        in {
          default = pkgs.mkShellNoCC {
            packages = [ lean pkgs.git pkgs.curl ];
          };
        }) assets;
    };
}
