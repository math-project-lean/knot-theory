import KnotHolonomy.ContractRevision20261114.ActualCapComplexGlobalD029
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler/guard0.

The EXACT prior028/029 C-valued tangent Pi carrier has pointwise COMPLEX
scalars on its VALUES only, while tangent alternation and chart calculus
remain REAL. Its genuine chart-infinity criterion is an actual complex
submodule. The exact already-constructed C-assembled D is COMPLEX linear:
constant c uses the real CLM c*id on coefficient CAMs, its actual Frechet
chain rule, and the UNSCALED alternatize finite-sum scalar commutation.
No wanted complex-linearity is a premise. No ComplexModule on full
AdjointModel, character/admissibility condition, curved native-D/physical
connection/gauge identification, primitive or PD theorem is supplied.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualCapComplexLinearDifferential030
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
open KnotHolonomy.ContractRevision20261114.ActualCapComplexGlobalD029

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

private abbrev ComplexRaw (k : ℕ) : Type :=
  letI := capInteriorEuclideanChartedSpace x d n hn
  (p : ActualCapInterior x d n hn) → TangentSpace 𝓘(ℝ,E4) p [⋀^Fin k]→L[ℝ] ℂ

private def complexCoordinate (k : ℕ) (A : ComplexRaw x d n hn k)
    (p : ActualCapInterior x d n hn) (z : E4) : E4 [⋀^Fin k]→L[ℝ] ℂ := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let c := chartAt E4 p
  exact (A (c.symm z)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

private def ComplexSmooth (k : ℕ) (A : ComplexRaw x d n hn k) : Prop :=
  letI := capInteriorEuclideanChartedSpace x d n hn
  ∀ p : ActualCapInterior x d n hn,
    ContDiffOn ℝ ∞ (complexCoordinate x d n hn k A p) (chartAt E4 p).target

private def complexAssembledD (k : ℕ) (A : ComplexRaw x d n hn k) :
    ComplexRaw x d n hn (k + 1) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact fun p =>
    (extDerivWithin (complexCoordinate x d n hn k A p)
      (chartAt E4 p).target ((chartAt E4 p) p)).compContinuousLinearMap
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((chartAt E4 p) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (chartAt E4 p) p))

universe uX uV uW

-- The fixed-chain calculus is proved on OPAQUE normed coefficient spaces
-- before substituting CAMs, keeping the intermediate dictionaries exact.
private theorem fixedPostmap_hasFDerivWithinAt
    {X : Type uX} {V : Type uV} {W : Type uW}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : V →L[ℝ] W) (A : X → V) (U : Set X) (x : X)
    (hA : DifferentiableWithinAt ℝ A U x) :
    HasFDerivWithinAt (fun y => P (A y)) (P.comp (fderivWithin ℝ A U x)) U x := by
  have hPder : HasFDerivAt (fun B : V => P B) P (A x) :=
    (P.hasStrictFDerivAt (x := A x)).hasFDerivAt
  exact HasFDerivAt.comp_hasFDerivWithinAt (𝕜 := ℝ) (E := X) (F := V) (G := W)
    x hPder hA.hasFDerivWithinAt

private theorem exteriorWithin_complex_smul (k : ℕ) (c : ℂ)
    (β : E4 → E4 [⋀^Fin k]→L[ℝ] ℂ) (U : Set E4) (z : E4)
    (hU : UniqueDiffWithinAt ℝ U z) (hβ : DifferentiableWithinAt ℝ β U z) :
    extDerivWithin (fun y => c • β y) U z = c • extDerivWithin β U z := by
  let P : (E4 [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (E4 [⋀^Fin k]→L[ℝ] ℂ) :=
    c • ContinuousLinearMap.id ℝ (E4 [⋀^Fin k]→L[ℝ] ℂ)
  have hchain : HasFDerivWithinAt (fun y => P (β y))
      (P.comp (fderivWithin ℝ β U z)) U z :=
    fixedPostmap_hasFDerivWithinAt (X := E4)
      (V := E4 [⋀^Fin k]→L[ℝ] ℂ) (W := E4 [⋀^Fin k]→L[ℝ] ℂ)
      (P := P) (A := β) (U := U) (x := z) (hA := hβ)
  have hdf := hchain.fderivWithin hU
  change fderivWithin ℝ (fun y => c • β y) U z = P.comp (fderivWithin ℝ β U z) at hdf
  have hcomp : P.comp (fderivWithin ℝ β U z) = c • fderivWithin ℝ β U z := by
    apply ContinuousLinearMap.ext
    intro w
    rfl
  change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin ℝ (fun y => c • β y) U z) =
    c • ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ β U z)
  rw [hdf,hcomp]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_smul c (fderivWithin ℝ β U z)

/-- Genuine C-valued smooth forms as a complex submodule of the literal
SAME original tangent-CAM Pi, with complex action only on C coefficients. -/
def capComplexSmoothSubmodule (k : ℕ) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    Submodule ℂ ((p : ActualCapInterior x d n hn) →
      TangentSpace 𝓘(ℝ,E4) p [⋀^Fin k]→L[ℝ] ℂ) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact
    { carrier := {A | ComplexSmooth x d n hn k A}
      zero_mem' := by
        intro p
        have he : complexCoordinate x d n hn k (fun _ => 0) p =
            (fun _ : E4 => (0 : E4 [⋀^Fin k]→L[ℝ] ℂ)) := by
          funext z
          apply ContinuousAlternatingMap.ext
          intro v
          rfl
        change ContDiffOn ℝ ∞ (complexCoordinate x d n hn k (fun _ => 0) p) (chartAt E4 p).target
        rw [he]
        exact contDiffOn_const
      add_mem' := by
        intro A B hA hB p
        have he : complexCoordinate x d n hn k (fun q => A q + B q) p =
            (fun z => complexCoordinate x d n hn k A p z + complexCoordinate x d n hn k B p z) := by
          funext z
          apply ContinuousAlternatingMap.ext
          intro v
          rfl
        change ContDiffOn ℝ ∞ (complexCoordinate x d n hn k (fun q => A q + B q) p) (chartAt E4 p).target
        rw [he]
        exact (hA p).add (hB p)
      smul_mem' := by
        intro c A hA p
        have he : complexCoordinate x d n hn k (fun q => c • A q) p =
            (fun z => c • complexCoordinate x d n hn k A p z) := by
          funext z
          apply ContinuousAlternatingMap.ext
          intro v
          rfl
        change ContDiffOn ℝ ∞ (complexCoordinate x d n hn k (fun q => c • A q) p) (chartAt E4 p).target
        rw [he]
        exact (hA p).const_smul c }

/-- COMPLEX linearity of the EXACT prior028/029 C-assembled D. Scalar
compatibility is a real bounded-postmap/finite-sum calculation above. -/
def capComplexDLinear (k : ℕ) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    (capComplexSmoothSubmodule x d n hn k) →ₗ[ℂ]
      (capComplexSmoothSubmodule x d n hn (k + 1)) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact
    { toFun := fun A => ⟨complexAssembledD x d n hn k A.val,
        (complexAssembledD_smooth_square x d n hn k A.val A.property).1⟩
      map_add' := by
        intro A B
        apply Subtype.ext
        funext p
        let c := chartAt E4 p
        let z := c p
        let U := c.target
        let L := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c p)
        have hz : z ∈ U := c.map_source (mem_chart_source E4 p)
        have hAs : ComplexSmooth x d n hn k A.val := A.property
        have hBs : ComplexSmooth x d n hn k B.val := B.property
        have hdA : DifferentiableWithinAt ℝ (complexCoordinate x d n hn k A.val p) U z :=
          (hAs p z hz).differentiableWithinAt (by simp)
        have hdB : DifferentiableWithinAt ℝ (complexCoordinate x d n hn k B.val p) U z :=
          (hBs p z hz).differentiableWithinAt (by simp)
        have he : complexCoordinate x d n hn k (fun q => A.val q + B.val q) p =
            (fun w => complexCoordinate x d n hn k A.val p w + complexCoordinate x d n hn k B.val p w) := by
          funext w
          apply ContinuousAlternatingMap.ext
          intro v
          rfl
        change (extDerivWithin (complexCoordinate x d n hn k (fun q => A.val q + B.val q) p) U z).compContinuousLinearMap L =
          (extDerivWithin (complexCoordinate x d n hn k A.val p) U z).compContinuousLinearMap L +
          (extDerivWithin (complexCoordinate x d n hn k B.val p) U z).compContinuousLinearMap L
        rw [he,extDerivWithin_fun_add (c.open_target.uniqueDiffOn z hz) hdA hdB]
        apply ContinuousAlternatingMap.ext
        intro v
        rfl
      map_smul' := by
        intro c A
        apply Subtype.ext
        funext p
        let b := chartAt E4 p
        let z := b p
        let U := b.target
        let L := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) b p)
        have hz : z ∈ U := b.map_source (mem_chart_source E4 p)
        have hAs : ComplexSmooth x d n hn k A.val := A.property
        have hdA : DifferentiableWithinAt ℝ (complexCoordinate x d n hn k A.val p) U z :=
          (hAs p z hz).differentiableWithinAt (by simp)
        have he : complexCoordinate x d n hn k (fun q => c • A.val q) p =
            (fun w => c • complexCoordinate x d n hn k A.val p w) := by
          funext w
          apply ContinuousAlternatingMap.ext
          intro v
          rfl
        change (extDerivWithin (complexCoordinate x d n hn k (fun q => c • A.val q) p) U z).compContinuousLinearMap L =
          c • (extDerivWithin (complexCoordinate x d n hn k A.val p) U z).compContinuousLinearMap L
        rw [he,exteriorWithin_complex_smul k c _ U z (b.open_target.uniqueDiffOn z hz) hdA]
        apply ContinuousAlternatingMap.ext
        intro v
        rfl }

end KnotHolonomy.ContractRevision20261114.ActualCapComplexLinearDifferential030
