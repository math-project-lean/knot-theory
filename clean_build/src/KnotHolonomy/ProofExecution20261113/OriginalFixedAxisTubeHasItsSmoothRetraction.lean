import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisNormalTubeAndGaussianPhase
import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts

noncomputable section
open Set Function KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedAxisTubeHasItsSmoothRetraction

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B850:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B727_AND_B837_PARENTS"

private abbrev Ambient := RoundS4CyclicGeometry.E5
private abbrev Sphere := RoundS4CyclicGeometry.S4

private def normalVector (z : ℝ × ℝ) : Ambient :=
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : Ambient) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : Ambient)

private def tangentProjection : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.id ℝ Ambient -
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).smulRight (EuclideanSpace.single 3 (1 : ℝ)) +
     (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).smulRight (EuclideanSpace.single 4 (1 : ℝ)))

private theorem tangentProjection_value (x : Ambient) :
    tangentProjection x = x - normalVector (x 3,x 4) := rfl

private theorem tangentProjection_coordinates (x : Ambient) :
    tangentProjection x 0 = x 0 ∧ tangentProjection x 1 = x 1 ∧
    tangentProjection x 2 = x 2 ∧ tangentProjection x 3 = 0 ∧ tangentProjection x 4 = 0 := by
  rw [tangentProjection_value]
  norm_num [normalVector,PiLp.single_apply]

private theorem tangentProjection_congr {x y : Ambient}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    tangentProjection x = tangentProjection y := by
  have hx := tangentProjection_coordinates x
  have hy := tangentProjection_coordinates y
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact hx.1.trans ((h0).trans hy.1.symm)
  · exact hx.2.1.trans (h1.trans hy.2.1.symm)
  · exact hx.2.2.1.trans (h2.trans hy.2.2.1.symm)
  · exact hx.2.2.2.1.trans hy.2.2.2.1.symm
  · exact hx.2.2.2.2.trans hy.2.2.2.2.symm

private def normalize (x : Ambient) : Ambient := ‖x‖⁻¹ • x

private theorem normalize_smooth {x : Ambient} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ normalize x := by
  unfold normalize
  exact ((contDiffAt_norm ℝ hx).fun_inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

private theorem normalize_unit {x : Ambient} (hx : x ≠ 0) : ‖normalize x‖ = 1 := by
  rw [normalize,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg x),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem cos_arcsin_positive_of_radius {s ε : ℝ} (hs : 0 ≤ s)
    (hsε : s < Real.sin ε) : 0 < Real.cos (Real.arcsin s) := by
  rw [Real.cos_arcsin]
  have hlt : s < 1 := hsε.trans_le (Real.sin_le_one _)
  have hsq := (sq_lt_sq₀ hs zero_le_one).mpr hlt
  rw [one_pow] at hsq
  exact Real.sqrt_pos.mpr (sub_pos.mpr hsq)

private theorem norm_of_inverse_scale {x b : Ambient} {a : ℝ}
    (ha : 0 < a) (hx : ‖x‖ = 1) (h : x = a⁻¹ • b) : ‖b‖ = a := by
  have hs : a⁻¹ * ‖b‖ = 1 := calc
    _ = ‖a⁻¹ • b‖ := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    _ = ‖x‖ := congrArg norm h.symm
    _ = 1 := hx
  calc
    ‖b‖ = a * (a⁻¹ * ‖b‖) := by rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    _ = a := by rw [hs,mul_one]

run_cmd recordBoundary "ORIGINAL_TANGENTIAL_PROJECTION_AND_SMOOTH_NORMALIZATION"

theorem the_original_fixed_axis_tube_has_its_smooth_retraction :
let E5 := RoundS4CyclicGeometry.E5;
let S4 := RoundS4CyclicGeometry.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
let radius := fun (z : W) => Real.sqrt (z.1^2 + z.2^2);
let normal := fun (z : W) =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let normalRead := fun (p : S4) => ((p : E5) 3, (p : E5) 4);
let basePart := fun (p : S4) => (p : E5) - normal (normalRead p);
let T : Set S4 := {p | basePart p ≠ 0};
∃ hT : IsOpen T,
  let U : TopologicalSpace.Opens S4 := ⟨T,hT⟩;
  ∃ axisProj : U → S4,
    ContMDiff (𝓡 4) (𝓡 4) ∞ axisProj ∧
    (∀ p : U, axisProj p ∈ RoundS4CyclicGeometry.axis ∧
      (axisProj p : E5) = ‖basePart p.val‖⁻¹ • basePart p.val) ∧
    (∀ y : Axis, (y : S4) ∈ T ∧
      ∀ hy : (y : S4) ∈ T, axisProj ⟨(y : S4),hy⟩ = (y : S4)) ∧
    (∀ (q : S4 → S4),
      (∀ p : S4, (q p : E5) 0 = (p : E5) 0 ∧
        (q p : E5) 1 = (p : E5) 1 ∧ (q p : E5) 2 = (p : E5) 2) →
      ∀ p : U, q p.val ∈ T ∧ ∀ hp : q p.val ∈ T, axisProj ⟨q p.val,hp⟩ = axisProj p) ∧
    (∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
      let D := {q : Axis × W | radius q.2 < ε};
      let tube := {p : S4 | radius (normalRead p) < Real.sin ε};
      ∃ incl : tube ⊆ T, ∃ e : ↥D ≃ₜ ↥tube,
        (∀ q : ↥D, ((e q : S4) : E5) =
          Real.cos (radius q.1.2) • ((q.1.1 : S4) : E5) +
          Real.sinc (radius q.1.2) • normal q.1.2) ∧
        (∀ q : ↥tube, axisProj ⟨q.val, incl q.property⟩ = ((e.symm q).1.1 : S4)) ∧
        (∀ q : ↥tube, (e.symm q).1.2 =
          (Real.sinc (Real.arcsin (radius (normalRead q.val))))⁻¹ • normalRead q.val)) := by
  intro E5 S4 Axis W radius normal normalRead basePart T
  have hBaseEq (p : S4) : basePart p = tangentProjection (p : E5) :=
    (tangentProjection_value p).symm
  have hBase : Continuous basePart := by
    rw [show basePart = (fun p : S4 => tangentProjection (p : E5)) from funext hBaseEq]
    exact tangentProjection.continuous.comp continuous_subtype_val
  have hT : IsOpen T := isOpen_compl_singleton.preimage hBase
  refine ⟨hT,?_⟩
  intro U
  have hIncl : ContMDiff (𝓡 4) (𝓡 4) ∞ (fun p : U => p.val) :=
    contMDiff_subtype_val
  have hCoe : ContMDiff (𝓡 4) 𝓘(ℝ,E5) ∞ (fun p : U => (p.val : E5)) :=
    contMDiff_coe_sphere.comp hIncl
  have hB : ContMDiff (𝓡 4) 𝓘(ℝ,E5) ∞ (fun p : U => basePart p.val) := by
    simp only [hBaseEq]
    exact tangentProjection.contDiff.contMDiff.comp hCoe
  let normalized : U → E5 := fun p => normalize (basePart p.val)
  have hNormalized : ContMDiff (𝓡 4) 𝓘(ℝ,E5) ∞ normalized := by
    intro p
    have hAt : ContMDiffAt 𝓘(ℝ,E5) 𝓘(ℝ,E5) ∞
        (normalize : E5 → E5) (basePart p.val) :=
      (normalize_smooth (x := basePart p.val) p.property).contMDiffAt
    change ContMDiffAt (𝓡 4) 𝓘(ℝ,E5) ∞ (normalize ∘ fun q : U => basePart q.val) p
    exact hAt.comp p (hB p)
  have hNorm (p : U) : normalized p ∈ S4 :=
    mem_sphere_zero_iff_norm.mpr (normalize_unit p.property)
  let axisProj : U → S4 := fun p => ⟨normalized p,hNorm p⟩
  have hSmooth : ContMDiff (𝓡 4) (𝓡 4) ∞ axisProj :=
    ContMDiff.codRestrict_sphere hNormalized hNorm
  refine ⟨axisProj,hSmooth,?_,?_,?_,?_⟩
  · intro p
    have hC := tangentProjection_coordinates (p.val : E5)
    have h3 : basePart p.val 3 = 0 := (congrArg (fun x : E5 => x 3) (hBaseEq p.val)).trans hC.2.2.2.1
    have h4 : basePart p.val 4 = 0 := (congrArg (fun x : E5 => x 4) (hBaseEq p.val)).trans hC.2.2.2.2
    refine ⟨?_,rfl⟩
    change (normalize (basePart p.val)) 3 = 0 ∧ (normalize (basePart p.val)) 4 = 0
    simp only [normalize,PiLp.smul_apply,smul_eq_mul,h3,h4,mul_zero,and_true]
  · intro y
    have hBaseAxis : basePart (y : S4) = ((y : S4) : E5) := by
      change ((y : S4) : E5) - normal (((y : S4) : E5) 3, ((y : S4) : E5) 4) = _
      rw [y.property.1,y.property.2]
      simp [normal]
    have hUnit : ‖((y : S4) : E5)‖ = 1 := mem_sphere_zero_iff_norm.mp (y : S4).property
    have hYT : (y : S4) ∈ T := by
      change basePart (y : S4) ≠ 0
      rw [hBaseAxis]
      exact norm_ne_zero_iff.mp (hUnit.trans_ne one_ne_zero)
    refine ⟨hYT,?_⟩
    intro hy
    apply Subtype.ext
    change normalize (basePart (y : S4)) = ((y : S4) : E5)
    rw [hBaseAxis,normalize,hUnit,inv_one,one_smul]
  · intro q hq p
    have hc := hq p.val
    have hEq : basePart (q p.val) = basePart p.val := by
      rw [hBaseEq,hBaseEq]
      exact tangentProjection_congr hc.1 hc.2.1 hc.2.2
    have hP : q p.val ∈ T := by
      change basePart (q p.val) ≠ 0
      rw [hEq]
      exact p.property
    refine ⟨hP,?_⟩
    intro hp
    apply Subtype.ext
    change normalize (basePart (q p.val)) = normalize (basePart p.val)
    rw [hEq]
  · intro ε hε hπ D tube
    obtain ⟨_,F,_,hF,_,_,hTube⟩ :=
      S4ActualFixedAxisNormalTubeAndGaussianPhase.the_original_fixed_axis_has_its_actual_normal_tube_and_phase
    obtain ⟨_,_,_,_,e,he,hInv⟩ := hTube ε hε hπ
    have hCos (p : tube) : 0 < Real.cos (Real.arcsin (radius (normalRead p.val))) :=
      cos_arcsin_positive_of_radius (Real.sqrt_nonneg _) p.property
    have hNormBase (p : tube) :
        ‖basePart p.val‖ = Real.cos (Real.arcsin (radius (normalRead p.val))) := by
      have hx : ‖(((e.symm p).1.1 : S4) : E5)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp ((e.symm p).1.1 : S4).property
      exact norm_of_inverse_scale (hCos p) hx (hInv p).1
    have incl : tube ⊆ T := by
      intro p hp
      change basePart p ≠ 0
      exact norm_ne_zero_iff.mp ((hNormBase ⟨p,hp⟩).trans_ne (hCos ⟨p,hp⟩).ne')
    refine ⟨incl,e,?_,?_,?_⟩
    · intro p
      have h : (e p : S4) = F p.1 := he p
      rw [h]
      exact hF p.1.1 p.1.2
    · intro p
      apply Subtype.ext
      change normalize (basePart p.val) = (((e.symm p).1.1 : S4) : E5)
      rw [normalize,hNormBase p]
      exact (hInv p).1.symm
    · intro p
      exact (hInv p).2

run_cmd recordBoundary "ACTUAL_TUBE_RETRACTION_AND_LITERAL_NORMAL_READ"

end KnotHolonomy.ProofExecution20261113.OriginalFixedAxisTubeHasItsSmoothRetraction
