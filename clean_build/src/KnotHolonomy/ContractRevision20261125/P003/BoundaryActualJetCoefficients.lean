import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetPointwise
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetEnergy

/-!
Actual finite Hilbert arrays of the ORIGINAL jetAt, evaluated in the
original globally smooth patchedConeFrame. Every norm square is the exact
same physical frame energy. Global continuity is proved in fixed retained
charts from the actual jet readback and the original smooth tangent frame.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetCoefficients
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development
open SingularAnalysis.SU2HilbertTrace SphereIntegration
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets CovariantSobolev
open BoundaryI01Atlas BoundaryActualCore BoundaryActualCoreRecovery BoundaryActualCoreSmoothness
open BoundaryActualJetFamilies BoundaryActualJetPointwise BoundaryActualJetReadback
open BoundaryActualJetEnergy BoundaryOriginalJetRanks

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

abbrev ScalarCoefficients (k : ℕ) :=
  PiLp 2 (fun _ : Fin (tensorRank 0 k) → Fin 3 => HilbertSU2)
abbrev CovectorCoefficients (k : ℕ) :=
  PiLp 2 (fun _ : Fin (tensorRank 1 k) → Fin 3 => HilbertSU2)

def scalarCoefficients (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) : ScalarCoefficients k :=
  WithLp.toLp 2 (fun index => scalarJetAt S hS side u k q
    (fun j => patchedConeFrame _ (n : ℝ) circle0 q (index j)))

def covectorCoefficients (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) : CovectorCoefficients k :=
  WithLp.toLp 2 (fun index => covectorJetAt S hS side u k q
    (fun j => patchedConeFrame _ (n : ℝ) circle0 q (index j)))

def scalarCoefficientsLinear (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) : Core S hS side →ₗ[ℝ] ScalarCoefficients k where
  toFun u := scalarCoefficients S hS side circle0 u k q
  map_add' u w := by
    apply PiLp.ext
    intro index
    exact (scalarJetAtLinear S hS side k q
      (fun j => patchedConeFrame _ (n : ℝ) circle0 q (index j))).map_add u w
  map_smul' r u := by
    apply PiLp.ext
    intro index
    exact (scalarJetAtLinear S hS side k q
      (fun j => patchedConeFrame _ (n : ℝ) circle0 q (index j))).map_smul r u

def covectorCoefficientsLinear (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) : Core S hS side →ₗ[ℝ] CovectorCoefficients k where
  toFun u := covectorCoefficients S hS side circle0 u k q
  map_add' u w := by
    apply PiLp.ext
    intro index
    exact (covectorJetAtLinear S hS side k q
      (fun j => patchedConeFrame _ (n : ℝ) circle0 q (index j))).map_add u w
  map_smul' r u := by
    apply PiLp.ext
    intro index
    exact (covectorJetAtLinear S hS side k q
      (fun j => patchedConeFrame _ (n : ℝ) circle0 q (index j))).map_smul r u

@[simp] theorem scalarCoefficientsLinear_apply (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (circle0 : Circle) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) (u : Core S hS side) :
    scalarCoefficientsLinear S hS side circle0 k q u = scalarCoefficients S hS side circle0 u k q := rfl

@[simp] theorem covectorCoefficientsLinear_apply (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (circle0 : Circle) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) (u : Core S hS side) :
    covectorCoefficientsLinear S hS side circle0 k q u = covectorCoefficients S hS side circle0 u k q := rfl

theorem scalarCoefficient_continuous (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (index : Fin (tensorRank 0 k) → Fin 3) :
    Continuous (fun q => scalarJetAt S hS side u k q
      (fun j => patchedConeFrame _ (n : ℝ) circle0 q (index j))) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let Y := ASDGeometry.endKnot (K := K) side
  have hp : p ∈ (regularChart Y p).source := mem_chart_source E3 p
  have ht : ContinuousOn (fun q => scalarJet S hS side u k (.inr p) (regularChart Y p q))
      (regularChart Y p).source :=
    (scalarJet_smooth S hS side u k (.inr p)).continuousOn.comp
      (regularChart Y p).continuousOn_toFun (fun q hq => (regularChart Y p).map_source hq)
  have hv : ContinuousOn (fun q => fun j : Fin (0+k) =>
      chartForward Y p (⟨q,patchedConeFrame Y (n : ℝ) circle0 q
        (index (Fin.cast (tensorRank_eq_add 0 k).symm j))⟩ : TangentBundle (𝓡 3) (Complement Y)))
      (regularChart Y p).source := by
    apply continuousOn_pi.mpr
    intro j
    exact (chartForward_smoothOn Y p).continuousOn.comp
      (patchedConeFrame_contMDiff Y (Nat.cast_ne_zero.mpr hS.metric.1.ne') circle0
        (index (Fin.cast (tensorRank_eq_add 0 k).symm j))).continuous.continuousOn (fun q hq => hq)
  have he := ht.eval hv
  have hf := he.congr (fun q hq => scalarJetAt_regular_point S hS side u p q hq k
    (fun j => patchedConeFrame Y (n : ℝ) circle0 q (index j)))
  exact hf.continuousAt ((regularChart Y p).open_source.mem_nhds hp)

theorem covectorCoefficient_continuous (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (index : Fin (tensorRank 1 k) → Fin 3) :
    Continuous (fun q => covectorJetAt S hS side u k q
      (fun j => patchedConeFrame _ (n : ℝ) circle0 q (index j))) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let Y := ASDGeometry.endKnot (K := K) side
  have hp : p ∈ (regularChart Y p).source := mem_chart_source E3 p
  have ht : ContinuousOn (fun q => covectorJet S hS side u k (.inr p) (regularChart Y p q))
      (regularChart Y p).source :=
    (covectorJet_smooth S hS side u k (.inr p)).continuousOn.comp
      (regularChart Y p).continuousOn_toFun (fun q hq => (regularChart Y p).map_source hq)
  have hv : ContinuousOn (fun q => fun j : Fin (1+k) =>
      chartForward Y p (⟨q,patchedConeFrame Y (n : ℝ) circle0 q
        (index (Fin.cast (tensorRank_eq_add 1 k).symm j))⟩ : TangentBundle (𝓡 3) (Complement Y)))
      (regularChart Y p).source := by
    apply continuousOn_pi.mpr
    intro j
    exact (chartForward_smoothOn Y p).continuousOn.comp
      (patchedConeFrame_contMDiff Y (Nat.cast_ne_zero.mpr hS.metric.1.ne') circle0
        (index (Fin.cast (tensorRank_eq_add 1 k).symm j))).continuous.continuousOn (fun q hq => hq)
  have he := ht.eval hv
  have hf := he.congr (fun q hq => covectorJetAt_regular_point S hS side u p q hq k
    (fun j => patchedConeFrame Y (n : ℝ) circle0 q (index j)))
  exact hf.continuousAt ((regularChart Y p).open_source.mem_nhds hp)

theorem scalarCoefficients_continuous (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ) :
    Continuous (scalarCoefficients S hS side circle0 u k) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (tensorRank 0 k) → Fin 3 => HilbertSU2)).symm.continuous.comp
    (continuous_pi (fun index => scalarCoefficient_continuous S hS side circle0 u k index))

theorem covectorCoefficients_continuous (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ) :
    Continuous (covectorCoefficients S hS side circle0 u k) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (tensorRank 1 k) → Fin 3 => HilbertSU2)).symm.continuous.comp
    (continuous_pi (fun index => covectorCoefficient_continuous S hS side circle0 u k index))

theorem scalarCoefficients_aestronglyMeasurable (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (μ : Measure (Complement (ASDGeometry.endKnot (K := K) side))) :
    AEStronglyMeasurable (scalarCoefficients S hS side circle0 u k) μ :=
  (scalarCoefficients_continuous S hS side circle0 u k).aestronglyMeasurable

theorem covectorCoefficients_aestronglyMeasurable (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (μ : Measure (Complement (ASDGeometry.endKnot (K := K) side))) :
    AEStronglyMeasurable (covectorCoefficients S hS side circle0 u k) μ :=
  (covectorCoefficients_continuous S hS side circle0 u k).aestronglyMeasurable

theorem scalarCoefficients_norm_sq (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) :
    ‖scalarCoefficients S hS side circle0 u k q‖ ^ 2 = scalarEnergy S hS side circle0 u k q := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem covectorCoefficients_norm_sq (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) :
    ‖covectorCoefficients S hS side circle0 u k q‖ ^ 2 = covectorEnergy S hS side circle0 u k q := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

#print axioms scalarCoefficientsLinear
#print axioms covectorCoefficientsLinear
#print axioms scalarCoefficients_continuous
#print axioms covectorCoefficients_continuous
#print axioms scalarCoefficients_norm_sq
#print axioms covectorCoefficients_norm_sq

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetCoefficients
