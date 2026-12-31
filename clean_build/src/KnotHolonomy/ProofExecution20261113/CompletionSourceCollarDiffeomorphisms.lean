import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCollarEnds
import KnotHolonomy.Dots.Development.ImmersedCobordism.SourceCollarDiffeomorphisms

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

/-! Exact global-width source collar inverses on their actual open ranges. -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.CompletionSourceCollarDiffeomorphisms
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
variable {K : Representative}
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

def outerRestrictedSourceOpen (d : ImmersedDisk K) : TopologicalSpace.Opens (PuncturedSource d) :=
  ⟨range (restrictedOuterSourceCollar d), (restrictedOuterSourceCollar_isOpenEmbedding d).isOpen_range⟩
def innerRestrictedSourceOpen (d : ImmersedDisk K) : TopologicalSpace.Opens (PuncturedSource d) :=
  ⟨range (restrictedInnerSourceCollar d), (restrictedInnerSourceCollar_isOpenEmbedding d).isOpen_range⟩

def outerRestrictedSourceHomeomorph (d : ImmersedDisk K) :
    (Circle × CollarTime (globalCollarWidth d)) ≃ₜ outerRestrictedSourceOpen d :=
  (restrictedOuterSourceCollar_isOpenEmbedding d).isEmbedding.toHomeomorph
def innerRestrictedSourceHomeomorph (d : ImmersedDisk K) :
    (Circle × CollarTime (globalCollarWidth d)) ≃ₜ innerRestrictedSourceOpen d :=
  (restrictedInnerSourceCollar_isOpenEmbedding d).isEmbedding.toHomeomorph

def outerRestrictedSourceOldPoint (d : ImmersedDisk K) (x : outerRestrictedSourceOpen d) :
    outerSourceNeighborhood d :=
  ⟨x.val, by
    obtain ⟨p, hp⟩ := x.property
    rw [← hp]
    exact (outerSourceCollarHomeomorph d (globalSourceCollarInclusion d p)).property⟩
def innerRestrictedSourceOldPoint (d : ImmersedDisk K) (x : innerRestrictedSourceOpen d) :
    innerSourceNeighborhood d :=
  ⟨x.val, by
    obtain ⟨p, hp⟩ := x.property
    rw [← hp]
    exact (innerSourceCollarHomeomorph d (globalSourceCollarInclusion d p)).property⟩

theorem outerRestrictedSourceOldPoint_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (outerRestrictedSourceOldPoint d) :=
  (ContMDiff.subtypeVal_comp_iff (⟨outerSourceNeighborhood d, outerSourceNeighborhood_isOpen d⟩ : TopologicalSpace.Opens (PuncturedSource d)) _).mp
    (contMDiff_subtype_val (U := outerRestrictedSourceOpen d))
theorem innerRestrictedSourceOldPoint_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (innerRestrictedSourceOldPoint d) :=
  (ContMDiff.subtypeVal_comp_iff (⟨innerSourceNeighborhood d, innerSourceNeighborhood_isOpen d⟩ : TopologicalSpace.Opens (PuncturedSource d)) _).mp
    (contMDiff_subtype_val (U := innerRestrictedSourceOpen d))

theorem outerRestrictedSource_inverse_old (d : ImmersedDisk K) (x : outerRestrictedSourceOpen d) :
    globalSourceCollarInclusion d ((outerRestrictedSourceHomeomorph d).symm x) =
      (outerSourceCollarHomeomorph d).symm (outerRestrictedSourceOldPoint d x) := by
  apply (outerSourceCollarHomeomorph d).injective
  rw [(outerSourceCollarHomeomorph d).apply_symm_apply]
  apply Subtype.ext
  change outerSourceCollar d (globalSourceCollarInclusion d ((outerRestrictedSourceHomeomorph d).symm x)) = x.val
  exact congrArg Subtype.val ((outerRestrictedSourceHomeomorph d).apply_symm_apply x)
theorem innerRestrictedSource_inverse_old (d : ImmersedDisk K) (x : innerRestrictedSourceOpen d) :
    globalSourceCollarInclusion d ((innerRestrictedSourceHomeomorph d).symm x) =
      (innerSourceCollarHomeomorph d).symm (innerRestrictedSourceOldPoint d x) := by
  apply (innerSourceCollarHomeomorph d).injective
  rw [(innerSourceCollarHomeomorph d).apply_symm_apply]
  apply Subtype.ext
  change innerSourceCollar d (globalSourceCollarInclusion d ((innerRestrictedSourceHomeomorph d).symm x)) = x.val
  exact congrArg Subtype.val ((innerRestrictedSourceHomeomorph d).apply_symm_apply x)

run_cmd do let e ← IO.getStderr; e.putStrLn "B86:OLD_INVERSE:NOT_PASS"; e.flush

theorem outerRestrictedSource_inverse_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) sourceCollarModel ∞ (outerRestrictedSourceHomeomorph d).symm := by
  have hold := (outerSourceCollarHomeomorph_symm_smooth d).comp (outerRestrictedSourceOldPoint_smooth d)
  have hs : ContMDiff (𝓡∂ 2) (𝓡 1) ∞
      (fun x : outerRestrictedSourceOpen d => ((outerRestrictedSourceHomeomorph d).symm x).1) :=
    hold.fst.congr (fun x => congrArg Prod.fst (outerRestrictedSource_inverse_old d x))
  have htval : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun x : outerRestrictedSourceOpen d => (((outerRestrictedSourceHomeomorph d).symm x).2 : ℝ)) :=
    ((collarTime_value_smooth (uniformCollarWidth d)).comp hold.snd).congr
      (fun x => congrArg (fun p : Circle × CollarTime (uniformCollarWidth d) => (p.2 : ℝ))
        (outerRestrictedSource_inverse_old d x))
  have ht : ContMDiff (𝓡∂ 2) (𝓡∂ 1) ∞
      (fun x : outerRestrictedSourceOpen d => ((outerRestrictedSourceHomeomorph d).symm x).2) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement (collarTime_value_isImmersionOfComplement (globalCollarWidth d))]
    exact ⟨(outerRestrictedSourceHomeomorph d).symm.continuous.snd, htval⟩
  exact hs.prodMk ht

theorem innerRestrictedSource_inverse_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) sourceCollarModel ∞ (innerRestrictedSourceHomeomorph d).symm := by
  have hold := (innerSourceCollarHomeomorph_symm_smooth d).comp (innerRestrictedSourceOldPoint_smooth d)
  have hs : ContMDiff (𝓡∂ 2) (𝓡 1) ∞
      (fun x : innerRestrictedSourceOpen d => ((innerRestrictedSourceHomeomorph d).symm x).1) :=
    hold.fst.congr (fun x => congrArg Prod.fst (innerRestrictedSource_inverse_old d x))
  have htval : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun x : innerRestrictedSourceOpen d => (((innerRestrictedSourceHomeomorph d).symm x).2 : ℝ)) :=
    ((collarTime_value_smooth (uniformCollarWidth d)).comp hold.snd).congr
      (fun x => congrArg (fun p : Circle × CollarTime (uniformCollarWidth d) => (p.2 : ℝ))
        (innerRestrictedSource_inverse_old d x))
  have ht : ContMDiff (𝓡∂ 2) (𝓡∂ 1) ∞
      (fun x : innerRestrictedSourceOpen d => ((innerRestrictedSourceHomeomorph d).symm x).2) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement (collarTime_value_isImmersionOfComplement (globalCollarWidth d))]
    exact ⟨(innerRestrictedSourceHomeomorph d).symm.continuous.snd, htval⟩
  exact hs.prodMk ht

def outerRestrictedSourceCollarDiffeomorph (d : ImmersedDisk K) :
    Diffeomorph sourceCollarModel (𝓡∂ 2)
      (Circle × CollarTime (globalCollarWidth d)) (outerRestrictedSourceOpen d) ∞ where
  toEquiv := (outerRestrictedSourceHomeomorph d).toEquiv
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (outerRestrictedSourceOpen d) _).mp (restrictedOuterSourceCollar_smooth d)
  contMDiff_invFun := outerRestrictedSource_inverse_smooth d
def innerRestrictedSourceCollarDiffeomorph (d : ImmersedDisk K) :
    Diffeomorph sourceCollarModel (𝓡∂ 2)
      (Circle × CollarTime (globalCollarWidth d)) (innerRestrictedSourceOpen d) ∞ where
  toEquiv := (innerRestrictedSourceHomeomorph d).toEquiv
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (innerRestrictedSourceOpen d) _).mp (restrictedInnerSourceCollar_smooth d)
  contMDiff_invFun := innerRestrictedSource_inverse_smooth d

run_cmd do let e ← IO.getStderr; e.putStrLn "B86:DIFFEOMORPHS:NOT_PASS"; e.flush

theorem outerRestrictedSource_forward (d : ImmersedDisk K) :
    (outerRestrictedSourceCollarDiffeomorph d : Circle × CollarTime (globalCollarWidth d) → outerRestrictedSourceOpen d) =
      fun p => ⟨restrictedOuterSourceCollar d p, ⟨p, rfl⟩⟩ := rfl
theorem innerRestrictedSource_forward (d : ImmersedDisk K) :
    (innerRestrictedSourceCollarDiffeomorph d : Circle × CollarTime (globalCollarWidth d) → innerRestrictedSourceOpen d) =
      fun p => ⟨restrictedInnerSourceCollar d p, ⟨p, rfl⟩⟩ := rfl

theorem outerRestrictedSource_inverse_time (d : ImmersedDisk K) (x : outerRestrictedSourceOpen d) :
    (((outerRestrictedSourceCollarDiffeomorph d).symm x).2 : ℝ) = 1 - ‖(x.val : E2)‖ := by
  have h := congrArg (fun p : Circle × CollarTime (uniformCollarWidth d) => (p.2 : ℝ))
    (outerRestrictedSource_inverse_old d x)
  exact h.trans (outerSourceCollar_inverse_time d (outerRestrictedSourceOldPoint d x))
theorem innerRestrictedSource_inverse_time (d : ImmersedDisk K) (x : innerRestrictedSourceOpen d) :
    (((innerRestrictedSourceCollarDiffeomorph d).symm x).2 : ℝ) =
      ‖(x.val : E2) - (punctureGeometry d).center‖ - (punctureGeometry d).radius := by
  have h := congrArg (fun p : Circle × CollarTime (uniformCollarWidth d) => (p.2 : ℝ))
    (innerRestrictedSource_inverse_old d x)
  exact h.trans (innerSourceCollar_inverse_time d (innerRestrictedSourceOldPoint d x))
theorem outerRestrictedSource_inverse_circle (d : ImmersedDisk K) (x : outerRestrictedSourceOpen d) :
    (((outerRestrictedSourceCollarDiffeomorph d).symm x).1 : ℂ) =
      Complex.orthonormalBasisOneI.repr.symm (‖(x.val : E2)‖⁻¹ • (x.val : E2)) := by
  have h := congrArg (fun p : Circle × CollarTime (uniformCollarWidth d) => (p.1 : ℂ))
    (outerRestrictedSource_inverse_old d x)
  exact h.trans (outerSourceCollar_inverse_circle d (outerRestrictedSourceOldPoint d x))
theorem innerRestrictedSource_inverse_circle (d : ImmersedDisk K) (x : innerRestrictedSourceOpen d) :
    (((innerRestrictedSourceCollarDiffeomorph d).symm x).1 : ℂ) =
      Complex.orthonormalBasisOneI.repr.symm
        (‖(x.val : E2) - (punctureGeometry d).center‖⁻¹ • ((x.val : E2) - (punctureGeometry d).center)) := by
  have h := congrArg (fun p : Circle × CollarTime (uniformCollarWidth d) => (p.1 : ℂ))
    (innerRestrictedSource_inverse_old d x)
  exact h.trans (innerSourceCollar_inverse_circle d (innerRestrictedSourceOldPoint d x))

run_cmd do let e ← IO.getStderr; e.putStrLn "B86:INVERSE_VALUES:NOT_PASS"; e.flush
theorem range_restrictedOuterSourceCollar (d : ImmersedDisk K) :
    range (restrictedOuterSourceCollar d) =
      {x : PuncturedSource d | 1 - globalCollarWidth d < ‖(x : E2)‖} := by
  ext x
  constructor
  · intro hx
    let q : outerRestrictedSourceOpen d := ⟨x, hx⟩
    have ht := ((outerRestrictedSourceCollarDiffeomorph d).symm q).2.property.2
    rw [outerRestrictedSource_inverse_time] at ht
    change 1 - ‖(x : E2)‖ < globalCollarWidth d at ht
    change 1 - globalCollarWidth d < ‖(x : E2)‖
    linarith
  · intro hx
    change 1 - globalCollarWidth d < ‖(x : E2)‖ at hx
    have hW : x ∈ outerSourceNeighborhood d := by
      change 1 - uniformCollarWidth d < ‖(x : E2)‖
      linarith [(globalCollarWidth_properties d).2.1]
    let q : outerSourceNeighborhood d := ⟨x, hW⟩
    let p := (outerSourceCollarHomeomorph d).symm q
    have hp : (p.2 : ℝ) < globalCollarWidth d := by
      have h := outerSourceCollar_inverse_time d q
      change (p.2 : ℝ) = 1 - ‖(x : E2)‖ at h
      linarith
    let t : CollarTime (globalCollarWidth d) := ⟨(p.2 : ℝ), p.2.property.1, hp⟩
    refine ⟨(p.1, t), ?_⟩
    have hi : globalSourceCollarInclusion d (p.1, t) = p := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        rfl
    change outerSourceCollar d (globalSourceCollarInclusion d (p.1, t)) = x
    rw [hi]
    exact congrArg Subtype.val ((outerSourceCollarHomeomorph d).apply_symm_apply q)

theorem range_restrictedInnerSourceCollar (d : ImmersedDisk K) :
    range (restrictedInnerSourceCollar d) =
      {x : PuncturedSource d | dist (x : E2) (punctureGeometry d).center <
        (punctureGeometry d).radius + globalCollarWidth d} := by
  ext x
  constructor
  · intro hx
    let q : innerRestrictedSourceOpen d := ⟨x, hx⟩
    have ht := ((innerRestrictedSourceCollarDiffeomorph d).symm q).2.property.2
    rw [innerRestrictedSource_inverse_time] at ht
    change ‖(x : E2) - (punctureGeometry d).center‖ - (punctureGeometry d).radius < globalCollarWidth d at ht
    change dist (x : E2) (punctureGeometry d).center < (punctureGeometry d).radius + globalCollarWidth d
    rw [dist_eq_norm]
    linarith
  · intro hx
    change dist (x : E2) (punctureGeometry d).center < (punctureGeometry d).radius + globalCollarWidth d at hx
    have hW : x ∈ innerSourceNeighborhood d := by
      change dist (x : E2) (punctureGeometry d).center <
        (punctureGeometry d).radius + uniformCollarWidth d
      linarith [(globalCollarWidth_properties d).2.1]
    let q : innerSourceNeighborhood d := ⟨x, hW⟩
    let p := (innerSourceCollarHomeomorph d).symm q
    have hp : (p.2 : ℝ) < globalCollarWidth d := by
      have h := innerSourceCollar_inverse_time d q
      change (p.2 : ℝ) = ‖(x : E2) - (punctureGeometry d).center‖ - (punctureGeometry d).radius at h
      rw [dist_eq_norm] at hx
      linarith
    let t : CollarTime (globalCollarWidth d) := ⟨(p.2 : ℝ), p.2.property.1, hp⟩
    refine ⟨(p.1, t), ?_⟩
    have hi : globalSourceCollarInclusion d (p.1, t) = p := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        rfl
    change innerSourceCollar d (globalSourceCollarInclusion d (p.1, t)) = x
    rw [hi]
    exact congrArg Subtype.val ((innerSourceCollarHomeomorph d).apply_symm_apply q)

theorem outerRestrictedSource_data_value (d : ImmersedDisk K) :
    outerRestrictedSourceCollarDiffeomorph d =
      { toEquiv := (outerRestrictedSourceHomeomorph d).toEquiv,
        contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (outerRestrictedSourceOpen d) _).mp (restrictedOuterSourceCollar_smooth d),
        contMDiff_invFun := outerRestrictedSource_inverse_smooth d } := rfl
theorem innerRestrictedSource_data_value (d : ImmersedDisk K) :
    innerRestrictedSourceCollarDiffeomorph d =
      { toEquiv := (innerRestrictedSourceHomeomorph d).toEquiv,
        contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (innerRestrictedSourceOpen d) _).mp (restrictedInnerSourceCollar_smooth d),
        contMDiff_invFun := innerRestrictedSource_inverse_smooth d } := rfl
run_cmd do let e ← IO.getStderr; e.putStrLn "B86:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.CompletionSourceCollarDiffeomorphisms
