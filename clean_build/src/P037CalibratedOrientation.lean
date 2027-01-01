import P037SmoothGluing
import TauCeti.Geometry.Manifold.Orientation.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1400000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Calibration
open P037SmoothGluing

/-- The actual real calibration represented as a unit; the proof below
identifies its literal real value wherever the calibration is signed. -/
def signUnit (r : ℝ) : ℤˣ := if 0 < r then 1 else -1

theorem signUnit_real (r : ℝ) (hr : r ^ 2 = 1) : ((signUnit r : ℤ) : ℝ) = r := by
  by_cases h : 0 < r
  · have he : r = 1 := by nlinarith
    norm_num [signUnit,he]
  · have he : r = -1 := by nlinarith
    norm_num [signUnit,he]

variable {X E ι κ : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype κ]
  (C : ι → OpenPartialHomeomorph X E)
  (cover : ∀ p : X, ∃ i, p ∈ (C i).source)
  (ε : ι → E → ℝ)
  (signed : ∀ i z, z ∈ (C i).target → ε i z ^ 2 = 1)
  (locallyConstant : ∀ i z, z ∈ (C i).target → ∀ᶠ w in 𝓝 z, ε i w = ε i z)
  (positive : ∀ i j z, z ∈ ((C i).symm.trans (C j)).source →
    0 < ε j (((C i).symm.trans (C j)) z) *
      (fderiv ℝ ((C i).symm.trans (C j)) z).det * ε i z)

include signed locallyConstant positive in
/-- A calibrated actual chart cover defines a genuine global orientation.
The real sign is read in the literal source charts, including both signs. -/
def lift (model : Orientation ℝ E κ) (dim : Fintype.card κ = Module.finrank ℝ E) :
    letI := chartedOfCover C cover
    TauCeti.Manifold.OrientationLift 𝓘(ℝ,E) X κ := by
  letI := chartedOfCover C cover
  exact {
    modelOrientation := model
    card_eq := dim
    sign := fun p q => signUnit (ε (Classical.choose (cover p))
      (C (Classical.choose (cover p)) q.val))
    locallyConstant_sign := by
      intro p
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro q
      let i := Classical.choose (cover p)
      have hq : q.val ∈ (C i).source := q.property
      have hc : ContinuousAt (fun a : (C i).source => C i a.val) q :=
        ((C i).continuousAt hq).comp continuous_subtype_val.continuousAt
      have he := hc.eventually (locallyConstant i (C i q.val) ((C i).map_source hq))
      filter_upwards [he] with a ha
      exact congrArg signUnit ha
    compatible := by
      intro p q a hp hq
      let i := Classical.choose (cover p)
      let j := Classical.choose (cover q)
      have hi : a ∈ (C i).source := hp
      have hj : a ∈ (C j).source := hq
      have hz : C i a ∈ ((C i).symm.trans (C j)).source := by
        refine ⟨(C i).map_source hi,?_⟩
        change (C i).symm (C i a) ∈ (C j).source
        exact (congrArg (fun b : X => b ∈ (C j).source) ((C i).left_inv hi)).mpr hj
      have hv : ((C i).symm.trans (C j)) (C i a) = C j a :=
        congrArg (fun b => C j b) ((C i).left_inv hi)
      have h := positive i j (C i a) hz
      rw [hv] at h
      simp only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,Set.range_id]
      change 0 < (((signUnit (ε i (C i a)) : ℤ) : ℝ)) *
        (((signUnit (ε j (C j a)) : ℤ) : ℝ)) *
        (fderivWithin ℝ ((C j) ∘ (C i).symm) univ (C i a)).det
      rw [signUnit_real _ (signed i _ ((C i).map_source hi)),
        signUnit_real _ (signed j _ ((C j).map_source hj)), fderivWithin_univ]
      have hF : (fun z => ((C i).symm.trans (C j)) z) = (C j) ∘ (C i).symm := rfl
      have hD : fderiv ℝ ((C i).symm.trans (C j)) (C i a) =
          fderiv ℝ ((C j) ∘ (C i).symm) (C i a) :=
        congrArg (fun f : E → E => fderiv ℝ f (C i a)) hF
      rw [hD] at h
      nlinarith }

def orientation (model : Orientation ℝ E κ) (dim : Fintype.card κ = Module.finrank ℝ E) :
    letI := chartedOfCover C cover
    TauCeti.Manifold.Orientation 𝓘(ℝ,E) X κ := by
  letI := chartedOfCover C cover
  exact TauCeti.Manifold.Orientation.mk (lift C cover ε (signed := signed) (locallyConstant := locallyConstant) (positive := positive) model dim)

#print axioms signUnit_real
#print axioms lift
#print axioms orientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Calibration
