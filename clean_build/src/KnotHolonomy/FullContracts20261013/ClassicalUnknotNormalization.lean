import KnotHolonomy.ProofContracts20261013.ClassicalSpectral
import KnotHolonomy.ProofContracts20261013.ClassicalPairing
import KnotHolonomy.Handoff20261011.ClassicalGenusComparison

/-!
The incoming unknot normalization for the full 03.06 endpoint contract.

The zero matrix is carried by actual integral H1 of an actual embedded Seifert
disk with the literal parametrized unknot boundary. The existence of that
geometric datum, and realization by actual all-loop Gauss maps, are separate
unproved construction outputs. A zero-dimensional numerical matrix alone is
not accepted as the geometric normalization.
-/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Module

namespace KnotHolonomy.FullContracts20261013.ClassicalUnknotNormalization
open KnotHolonomy.Geometry.SurfaceGenus
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.Classical

/-- Generated geometric data, never an assumed extra hypothesis on the knot.
The chart is an actual sphere chart covering the whole embedded disk. Only a
zero linking value is computed in this auxiliary chart, so reversing its
orientation cannot change the declared incoming signature normalization. -/
structure UnknotDiskData where
  surface : CompactOrientedSurface.{0}
  embedding : ClassicalGenusComparison.ClassicalSeifertSurface surface unknotRepresentative
  genusZero : ClassicalGenusComparison.HasClassicalGenus surface.core 0
  basis : Basis (Fin 0) ℤ (H1Z surface.core.carrier)
  chart : PartialHomeomorph S3 E3
  chartCovers : ∀ p : surface.core.carrier, embedding.map p ∈ chart.source

namespace UnknotDiskData

def spatial (D : UnknotDiskData) (p : D.surface.core.carrier) : E3 :=
  D.chart (D.embedding.map p)

/-- The unique bilinear form on the actual zero integral homology module.
Its agreement with geometric linking is an output below, not a definition. -/
def pairing (D : UnknotDiskData) :
    H1Z D.surface.core.carrier →ₗ[ℤ] H1Z D.surface.core.carrier →ₗ[ℤ] ℤ :=
  Matrix.toBilin D.basis (0 : Matrix (Fin 0) (Fin 0) ℤ)

def seifertMatrix (D : UnknotDiskData) : Matrix (Fin 0) (Fin 0) ℤ :=
  fun i j => D.pairing (D.basis i) (D.basis j)

def hermitianMatrix (D : UnknotDiskData) (omega : ℝ) : Matrix (Fin 0) (Fin 0) ℂ :=
  fun i j => (1 - spectralUnit omega) * (D.seifertMatrix i j : ℂ) +
    (1 - star (spectralUnit omega)) * (D.seifertMatrix j i : ℂ)

theorem hermitianMatrix_isHermitian (D : UnknotDiskData) (omega : ℝ) :
    (D.hermitianMatrix omega).IsHermitian := by
  change (D.hermitianMatrix omega).conjTranspose = D.hermitianMatrix omega
  ext i
  exact Fin.elim0 i

/-- Same positive-minus-negative Hermitian inertia and exp(4*pi*i*omega)
frequency as the target form. No free integer is supplied as carrier data. -/
def signature (D : UnknotDiskData) (omega : ℝ) : ℤ :=
  let ev := (D.hermitianMatrix_isHermitian omega).eigenvalues
  ((Finset.univ.filter (fun i => 0 < ev i)).card : ℤ) -
    ((Finset.univ.filter (fun i => ev i < 0)).card : ℤ)

theorem signature_eq_zero (D : UnknotDiskData) (omega : ℝ) :
    D.signature omega = 0 := by
  simp [signature]

/-- Literal B-minus-A Gauss map for every loop on the disk and every actual
disjoint pushed loop. Quantifying all loops outside the whole disk includes
every allowed positive normal offset; no chosen offset or preferred framing
can silently change this normalization. The pairing is evaluated on the
actual integral homology classes of the original two loops. -/
def AllLoopPairingRealization (D : UnknotDiskData) : Prop :=
  ∀ (a b : D.surface.core.carrier) (alpha : Path a a) (beta : Path b b)
    (alphaPlus : C(LoopCircle, E3)),
    Disjoint (Set.range alphaPlus) (Set.range D.spatial) →
      ∃ G : C(Torus, Sphere2),
        (∀ q : Torus,
          (G q : E3) =
            ‖D.spatial (closedLoopMap beta q.2) - alphaPlus q.1‖⁻¹ •
              (D.spatial (closedLoopMap beta q.2) - alphaPlus q.1)) ∧
        gaussCoordinate G = D.pairing (loopClassZ alpha) (loopClassZ beta)

end UnknotDiskData

/-- Atomic existence/realization supplier. This proposition is not proved by
defining the empty matrix or by its elementary inertia calculation. -/
def ConstructionGoal : Prop :=
  ∃ D : UnknotDiskData, D.AllLoopPairingRealization

end KnotHolonomy.FullContracts20261013.ClassicalUnknotNormalization
