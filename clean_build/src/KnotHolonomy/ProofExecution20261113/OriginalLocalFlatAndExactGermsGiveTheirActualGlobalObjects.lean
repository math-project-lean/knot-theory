import KnotHolonomy.ProofExecution20261113.TheOriginalConeL2ReadingHasTheExactNativeMeridionalConstraint
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
import KnotHolonomy.FullContracts20261013.FloerConstruction
import Mathlib.Analysis.Quaternion
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementPartition
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertConnection

noncomputable section
open Set Function MeasureTheory Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open RepresentationDeformation SingularAnalysis SingularAnalysis.FixedCone SphereIntegration
open SingularAnalysis.SU2HilbertTrace FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open BirthOriginalCompactPhysicalCore
open KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 197000
set_option maxHeartbeats 1500000000
set_option synthInstance.maxHeartbeats 8200000
set_option synthInstance.maxSize 8800
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects

private def Read (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ) : Prop :=
  (∀ q : ℍ,
    ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
    ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
    ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
  (∀ A : Matrix2, ψ A = ⟨(A 0 0).re,(A 0 0).im,(A 0 1).re,(A 0 1).im⟩) ∧
  ρ 1 = 1 ∧ (∀ q, ψ (ρ q) = q) ∧ (∀ q r, ρ (q*r) = ρ q * ρ r) ∧
  (∀ q, ρ (star q) = star (ρ q)) ∧
  (∀ q, (ρ q).det = ((Quaternion.normSq q : ℝ) : ℂ)) ∧
  (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ Quaternion.normSq q = 1) ∧
  (∀ q, ρ q ∈ su2 ↔ q.re = 0) ∧
  (∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A ∧ (ψ A).re = 0) ∧
  (∀ g : SU2, ρ (ψ g.val) = g.val ∧ Quaternion.normSq (ψ g.val) = 1 ∧
    ψ (g⁻¹ : SU2).val = star (ψ g.val))

private abbrev Sec (K : Representative) :=
  ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2)

private abbrev Raw (K : Representative) :=
  (p : Complement K) → TangentSpace (𝓡 3) p → ℍ

variable {K : Representative}

private def grad (ψ : Matrix2 →L[ℝ] ℍ) (C : FlatConnection K) (f : Sec K) : Raw K :=
  fun p v => ψ ((complementOriginalSmoothD0 K C.val.val C.val.property.1 C.val.property.2
    f p v).val)

private def BoundedExact (ν : ℕ) (C : FlatConnection K) : Prop :=
  ∀ (α : complementOriginalClosedOneForms K C.val.val C.val.property.1) (B : ℝ),
    (∀ p : Complement K,
      ‖(WithLp.toLp 2 (fun i => (originalPhysicalExtended K α.val).2 p
        (patchedConeFrame K (ν : ℝ) 1 p i)) : PiLp 2 (fun _ : Fin 3 => HilbertSU2))‖ ≤ B) →
    ∃ f : Sec K, complementOriginalSmoothD0 K C.val.val C.val.property.1
      C.val.property.2 f = α.val

private theorem closed_of_local (C : FlatConnection K)
    (α : ComplementOriginalSmoothOneForms K)
    (h : ∀ p : Complement K, ∃ f : Sec K, ∀ᶠ q in 𝓝 p,
      α q = complementOriginalSmoothD0 K C.val.val C.val.property.1 C.val.property.2 f q) :
    α ∈ complementOriginalClosedOneForms K C.val.val C.val.property.1 := by
  let D := nativeAdjointConnection (𝓡 3) C.val.val C.val.property.1
  change nativeSmoothD1 D α = 0
  funext p
  obtain ⟨f,hf⟩ := h p
  let β := complementOriginalSmoothD0 K C.val.val C.val.property.1 C.val.property.2 f
  have hb : nativeSmoothD1 D β = 0 :=
    complementOriginalSmoothD0_range_le_closed K C.val.val C.val.property.1
      C.val.property.2 C.property (show β ∈ LinearMap.range _ from ⟨f,rfl⟩)
  change ∀ᶠ q in 𝓝 p, α q = β q at hf
  have he (w : TangentSpace (𝓡 3) p) :
      (fun q => α q (FiberBundle.extend ComplementCoordinates w q)) =ᶠ[𝓝 p]
        (fun q => β q (FiberBundle.extend ComplementCoordinates w q)) := by
    filter_upwards [hf] with q hq
    exact congrArg (fun A : TangentSpace (𝓡 3) q →L[ℝ] su2 =>
      A (FiberBundle.extend ComplementCoordinates w q)) hq
  have hd (v w : TangentSpace (𝓡 3) p) :
      D (fun q => α q (FiberBundle.extend ComplementCoordinates w q)) p v =
      D (fun q => β q (FiberBundle.extend ComplementCoordinates w q)) p v := by
    unfold D
    rw [nativeAdjointConnection_apply, nativeAdjointConnection_apply,
      mvfderiv_eq_of_eventuallyEq (𝓡 3) (he w), hf.self_of_nhds]
  refine Eq.trans ?_ (congrFun hb p)
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [nativeSmoothD1_apply,nativeCovariantExteriorDerivative_apply_extend,
    hd,hf.self_of_nhds]

private theorem row_estimate (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ)
    (hρ : ∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A)
    (ν : ℕ) (α : ComplementOriginalSmoothOneForms K) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ (p : Complement K) i,
      ‖ψ (α p (patchedConeFrame K (ν : ℝ) 1 p i)).val‖ ≤ B) :
    ∃ T : ℝ, ∀ p : Complement K,
      ‖(WithLp.toLp 2 (fun i => (originalPhysicalExtended K α).2 p
        (patchedConeFrame K (ν : ℝ) 1 p i)) : PiLp 2 (fun _ : Fin 3 => HilbertSU2))‖ ≤ T := by
  let P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => HilbertSU2)).symm.toContinuousLinearMap
  let L := toActual.symm.toContinuousLinearMap
  refine ⟨‖P‖ * (‖L‖ * (‖ρ‖ * B)), ?_⟩
  intro p
  let x : Fin 3 → HilbertSU2 := fun i =>
    (originalPhysicalExtended K α).2 p (patchedConeFrame K (ν : ℝ) 1 p i)
  refine (P.le_opNorm x).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg P))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let v := patchedConeFrame K (ν : ℝ) 1 p i
  have hx : x i = L (α p v) := by
    change x i = toActual.symm (α p v)
    exact (toActual.eq_symm_apply).mpr (originalPhysicalExtended_apply K α p v).2
  rw [hx]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  change ‖(α p v).val‖ ≤ ‖ρ‖ * B
  calc
    _ = ‖ρ (ψ (α p v).val)‖ := by rw [hρ _ (α p v).property]
    _ ≤ _ := (ρ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb p i) (norm_nonneg ρ))

private theorem local_gradients_are_exact
    (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ)
    (hρ : ∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A)
    (ν : ℕ) (C : FlatConnection K) (hex : BoundedExact ν C)
    (u : Raw K) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ (p : Complement K) i, ‖u p (patchedConeFrame K (ν : ℝ) 1 p i)‖ ≤ B)
    (hloc : ∀ p : Complement K, ∃ f : Sec K, ∀ᶠ q in 𝓝 p, ∀ v, grad ψ C f q v = u q v) :
    ∃ f : Sec K, grad ψ C f = u := by
  choose f hf using hloc
  let β := fun p => complementOriginalSmoothD0 K C.val.val C.val.property.1
    C.val.property.2 (f p)
  let a := fun p => β p p
  have hread (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      ψ (a p v).val = u p v := (hf p).self_of_nhds v
  have hgerm (p : Complement K) : ∀ᶠ q in 𝓝 p, a q = β p q := by
    filter_upwards [hf p] with q hq
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    calc
      (a q v).val = ρ (ψ (a q v).val) := (hρ _ (a q v).property).symm
      _ = ρ (ψ (β p q v).val) := congrArg ρ ((hread q v).trans (hq v).symm)
      _ = _ := hρ _ (β p q v).property
  let α : ComplementOriginalSmoothOneForms K := ⟨a, by
    intro p
    refine ((β p).contMDiff p).congr_of_eventuallyEq ?_
    filter_upwards [hgerm p] with q hq
    exact congrArg (fun A => (⟨q,A⟩ :
      TotalSpace (ComplementCoordinates →L[ℝ] su2)
        (fun y : Complement K => TangentSpace (𝓡 3) y →L[ℝ] su2))) hq⟩
  have hc := closed_of_local C α (fun p => ⟨f p, hgerm p⟩)
  obtain ⟨T,hT⟩ := row_estimate ρ ψ hρ ν α B hB (fun p i =>
    (congrArg norm (hread p (patchedConeFrame K (ν : ℝ) 1 p i))).le.trans (hb p i))
  obtain ⟨s,hs⟩ := hex ⟨α,hc⟩ T hT
  refine ⟨s, ?_⟩
  funext p v
  unfold grad
  change complementOriginalSmoothD0 K C.val.val C.val.property.1 C.val.property.2 s = α at hs
  rw [hs]
  exact hread p v

private abbrev Smooth.{v₁} {F : Type v₁} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Complement K → F) (p : Complement K) := ContMDiffAt (𝓡 3) 𝓘(ℝ,F) ∞ f p

private def readFlat (ψ : Matrix2 →L[ℝ] ℍ) (J : FlatConnection K) : Raw K :=
  fun p v => ψ (J.val.val p v)

private theorem flat_of_germs (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ)
    (hρ : ∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A)
    (u : Raw K) (hloc : ∀ p, ∃ C : FlatConnection K,
      ∀ᶠ q in 𝓝 p, ∀ v, readFlat ψ C q v = u q v) :
    ∃ C : FlatConnection K, readFlat ψ C = u := by
  choose C hC using hloc
  let W : TangentMatrixForm (𝓡 3) (M := Complement K) := fun p => (C p).val.val p
  have hm : ∀ p v, W p v ∈ su2 := fun p => (C p).val.property.1 p
  have hr (p) (v : TangentSpace (𝓡 3) p) : ψ (W p v) = u p v :=
    (hC p).self_of_nhds v
  have hgerm (p : Complement K) : ∀ᶠ q in 𝓝 p, W q = (C p).val.val q := by
    filter_upwards [hC p] with q hq
    apply ContinuousLinearMap.ext
    intro v
    calc
      W q v = ρ (ψ (W q v)) := (hρ _ (hm q v)).symm
      _ = ρ (ψ ((C p).val.val q v)) := congrArg ρ ((hr q v).trans (hq v).symm)
      _ = _ := hρ _ ((C p).val.property.1 q v)
  have hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => W z.proj z.2) := by
    intro z
    refine ((C z.proj).val.property.2 z).congr_of_eventuallyEq ?_
    have hπ : Continuous (fun t : TangentBundle (𝓡 3) (Complement K) => t.proj) :=
      FiberBundle.continuous_proj ComplementCoordinates _
    filter_upwards [(hπ.tendsto z).eventually (hgerm z.proj)] with t ht
    exact congrArg (fun A : TangentSpace (𝓡 3) t.proj →L[ℝ] Matrix2 => A t.2) ht
  have hflat (p : Complement K) : complementCurvature K W p = 0 := by
    refine Eq.trans ?_ ((C p).property p)
    have hπ : Tendsto (extChartAt (𝓡 3) p).symm
        (𝓝 (extChartAt (𝓡 3) p p)) (𝓝 p) := by
      simpa only [extChartAt_to_inv] using (complementChartInverse_contMDiffAt K p
        (mem_extChartAt_target p)).continuousAt.tendsto
    have he : complementChartForm K W p =ᶠ[𝓝 (extChartAt (𝓡 3) p p)]
        complementChartForm K (C p).val.val p := by
      filter_upwards [hπ.eventually (hgerm p)] with x hx
      unfold complementChartForm coordinatePullback
      rw [hx]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change complementCurvature K W p v w = complementCurvature K (C p).val.val p v w
    rw [complementCurvature_apply,complementCurvature_apply]
    unfold matrixFormCurvature
    rw [he.eq_of_nhds,he.fderiv_eq]
  exact ⟨⟨⟨W,hm,hreg⟩,hflat⟩,funext fun p => funext (hr p)⟩

private theorem extend_smooth_near (V : Complement K → ℍ) (p : Complement K)
    (hV : ∀ᶠ q in 𝓝 p, Smooth V q) :
    ∃ W : Complement K → ℍ, ContMDiff (𝓡 3) 𝓘(ℝ,ℍ) ∞ W ∧ W =ᶠ[𝓝 p] V ∧
      ∀ q, ‖W q - V p‖ < 1 := by
  let _ : LocallyCompactSpace (Complement K) :=
    ChartedSpace.locallyCompactSpace ComplementCoordinates (Complement K)
  let _ : SigmaCompactSpace (Complement K) := inferInstance
  let _ : NormalSpace (Complement K) := inferInstance
  let U := interior {q | Smooth V q ∧ ‖V q - V p‖ < 1}
  have hp : p ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    have h := hV.self_of_nhds.continuousAt.sub (continuousAt_const (y := V p))
    exact hV.and (h.norm.eventually (gt_mem_nhds (by simp)))
  have ho : IsOpen U := isOpen_interior
  have hd : Disjoint Uᶜ {p} := by simp [hp]
  obtain ⟨χ,h0,h1,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡 3) (n := ⊤) ho.isClosed_compl isClosed_singleton hd
  let W := fun q => V p + χ q • (V q - V p)
  have hz (q) (hq : q ∉ U) : ∀ᶠ y in 𝓝 q, W y = V p := by
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show q ∈ Uᶜ from hq))] with y hy
    simp [W,hy]
  refine ⟨W,?_,?_,?_⟩
  · intro q
    by_cases hq : q ∈ U
    · have hs : Smooth V q := (interior_subset hq).1
      exact contMDiffAt_const.add ((χ.contMDiff q).smul (hs.sub contMDiffAt_const))
    · exact contMDiffAt_const.congr_of_eventuallyEq (hz q hq)
  · filter_upwards [h1.filter_mono (nhds_le_nhdsSet (mem_singleton p))] with y hy
    dsimp only [W]
    rw [hy, one_smul, add_comm, sub_add_cancel]
  · intro q
    by_cases hq : q ∈ U
    · have hq' : ‖V q - V p‖ < 1 := (interior_subset hq).2
      dsimp only [W]
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hχ q).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ q).2).trans_lt hq'
    · simp [(hz q hq).self_of_nhds]

private theorem extend_unit_near (V : Complement K → ℍ) (p : Complement K)
    (hV : ∀ᶠ q in 𝓝 p, Smooth V q ∧ ‖V q‖ = 1) :
    ∃ G : Complement K → ℍ, ContMDiff (𝓡 3) 𝓘(ℝ,ℍ) ∞ G ∧ G =ᶠ[𝓝 p] V ∧
      ∀ q, ‖G q‖ = 1 := by
  obtain ⟨W,hW,hW',hsmall⟩ := extend_smooth_near V p (hV.mono fun _ h => h.1)
  have hn (q) : W q ≠ 0 := by
    intro hz
    have h := hsmall q
    simp [hz,hV.self_of_nhds.2] at h
  refine ⟨fun y => ‖W y‖⁻¹ • W y, ?_, ?_, ?_⟩
  · intro q
    have hi : ContDiffAt ℝ ∞ (fun y : ℍ => y) (W q) := contDiffAt_id
    have hnormal : ContDiffAt ℝ ∞ (fun y : ℍ => ‖y‖⁻¹ • y) (W q) :=
      ((hi.norm ℝ (hn q)).inv (norm_ne_zero_iff.mpr (hn q))).smul hi
    exact hnormal.contMDiffAt.comp q (hW q)
  · filter_upwards [hW',hV] with q he hq
    simp only [he,hq.2,inv_one,one_smul]
  · intro q
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn q))]

private theorem local_flat (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ) (h : Read ρ ψ)
    (J : FlatConnection K) (V : Complement K → ℍ) (p : Complement K)
    (hV : ∀ᶠ q in 𝓝 p, Smooth V q ∧ ‖V q‖ = 1) :
    ∃ C : FlatConnection K, ∀ᶠ q in 𝓝 p, ∀ v,
      readFlat ψ C q v = star (V q) * (mvfderiv (𝓡 3) V q v + readFlat ψ J q v * V q) := by
  rcases h with ⟨_,_,_,hψ,hmul,_,_,hsu,_,hρ,hg⟩
  obtain ⟨G,hG,he,hn⟩ := extend_unit_near V p hV
  let g : Gauge K := ⟨fun q => ⟨ρ (G q), (hsu _).2 (by
    rw [Quaternion.normSq_eq_norm_mul_self,hn,one_mul])⟩,ρ.contMDiff.comp hG⟩
  let g' := Gauge.inv g
  let C : FlatConnection K := ⟨act g' J.val,fun q =>
    (complementCurvature_manifoldGaugeTransform_eq_zero_iff K J.val.val J.val.property.1
      J.val.property.2 g'.val g'.property q).mpr (J.property q)⟩
  refine ⟨C, ?_⟩
  filter_upwards [he.eventuallyEq_nhds] with q hq
  intro v
  rw [← mvfderiv_eq_of_eventuallyEq (𝓡 3) hq,← hq.eq_of_nhds]
  have hinv : ((g.val q)⁻¹ : SU2).val = ρ (star (G q)) := by
    have hi := (hg (g.val q)).2.2
    change ψ ((g.val q)⁻¹ : SU2).val = star (ψ (ρ (G q))) at hi
    rw [hψ] at hi
    exact ((hg ((g.val q)⁻¹)).1.symm.trans (congrArg ρ hi))
  have hcancel : ((g.val q)⁻¹ : SU2).val * (g.val q).val = 1 := by
    change (((g.val q)⁻¹ * g.val q : SU2) : Matrix2) = 1
    simp
  have hd : mvfderiv (𝓡 3) (fun y => (g.val y).val) q v =
      ρ (mvfderiv (𝓡 3) G q v) :=
    congrArg (fun L : TangentSpace (𝓡 3) q →L[ℝ] Matrix2 => L v)
      (clm_mvfderiv_comp (𝓡 3) ρ (hG.mdifferentiable (by simp) q))
  change ψ ((act (Gauge.inv g) J.val).val q v) = _
  rw [act_apply]
  change ψ (((g.val q)⁻¹ : SU2).val * J.val.val q v * (((g.val q)⁻¹)⁻¹ : SU2).val -
    mvfderiv (𝓡 3) (fun y => ((g.val y)⁻¹ : SU2).val) q v *
      (((g.val q)⁻¹)⁻¹ : SU2).val) = _
  rw [inv_inv,su2Inverse_mvfderiv_apply (𝓡 3) g.val v
    (g.property.mdifferentiable (by simp) q),neg_mul,sub_neg_eq_add,
    mul_assoc (_ * _),hcancel,mul_one,hd,hinv]
  refine Eq.trans (congrArg ψ ?_) (hψ _)
  unfold readFlat
  rw [hmul,map_add,hmul,(hρ _ (J.val.property.1 q v)).1]
  change _ = ρ (star (G q)) * (ρ (mvfderiv (𝓡 3) G q v) + J.val.val q v * (g.val q).val)
  rw [mul_add,← mul_assoc,add_comm]

private def field (ψ : Matrix2 →L[ℝ] ℍ) (s : Sec K) (p : Complement K) := ψ (s p).val

private def D (A : Raw K) (X : Complement K → ℍ) : Raw K :=
  fun p v => mvfderiv (𝓡 3) X p v + A p v * X p - X p * A p v

private theorem field_smooth (ψ : Matrix2 →L[ℝ] ℍ) (s : Sec K) :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℍ) ∞ (field ψ s) :=
  (ψ.comp SU2Coordinates.inclusion).contMDiff.comp
    ((contMDiff_trivial_section_iff (𝓡 3) su2 s).mp s.contMDiff)

private theorem read_native (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ)
    (h : Read ρ ψ) (C : FlatConnection K) (s : Sec K) :
    grad ψ C s = D (readFlat ψ C) (field ψ s) := by
  rcases h with ⟨_,_,_,hψ,hmul,_,_,_,_,hρ,_⟩
  have hm (A X : Matrix2) (hA : A ∈ su2) (hX : X ∈ su2) : ψ (A * X) = ψ A * ψ X := by
    refine (congrArg ψ ?_).trans (hψ _)
    rw [hmul,(hρ A hA).1,(hρ X hX).1]
  funext p v
  have hs := ((contMDiff_trivial_section_iff (𝓡 3) su2 s).mp s.contMDiff).mdifferentiable
    (by simp) p
  have hd : mvfderiv (𝓡 3) (field ψ s) p v = ψ (mvfderiv (𝓡 3) s p v).val :=
    congrArg (fun L : TangentSpace (𝓡 3) p →L[ℝ] ℍ => L v)
      (clm_mvfderiv_comp (𝓡 3) (ψ.comp SU2Coordinates.inclusion) hs)
  unfold grad complementOriginalSmoothD0 D
  rw [nativeSmoothD0_apply,nativeAdjointConnection_apply,hd]
  change ψ ((mvfderiv (𝓡 3) s p v).val +
    (C.val.val p v * (s p).val - (s p).val * C.val.val p v)) =
      ψ (mvfderiv (𝓡 3) s p v).val + ψ (C.val.val p v) * ψ (s p).val -
        ψ (s p).val * ψ (C.val.val p v)
  rw [map_add,map_sub,hm _ _ (C.val.property.1 p v) (s p).property,
    hm _ _ (s p).property (C.val.property.1 p v),add_sub_assoc]

private theorem imaginary_germ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ)
    (h : Read ρ ψ) (X : Complement K → ℍ) (p : Complement K)
    (hX : ∀ᶠ q in 𝓝 p, Smooth X q ∧ (X q).re = 0) :
    ∃ s : Sec K, field ψ s =ᶠ[𝓝 p] X := by
  rcases h with ⟨_,_,_,hψ,_,_,_,_,hmem,_,_⟩
  obtain ⟨W,hW,he,_⟩ := extend_smooth_near X p (hX.mono fun _ hx => hx.1)
  let I : ℍ →ₗ[ℝ] ℍ := {
    toFun := fun x => x.im
    map_add' := by intros; ext <;> simp
    map_smul' := by intros; ext <;> simp }
  let L : ℍ →L[ℝ] su2 := ((ρ.toLinearMap.comp I).codRestrict su2.toSubmodule
    (fun x => (hmem _).mpr (Quaternion.re_im x))).toContinuousLinearMap
  let s : Sec K := ⟨fun q => L (W q),
    (contMDiff_trivial_section_iff (𝓡 3) su2 _).mpr (L.contMDiff.comp hW)⟩
  refine ⟨s, ?_⟩
  filter_upwards [he,hX] with q hq hqx
  change ψ (ρ (W q).im) = X q
  rw [hψ,hq,← Quaternion.sub_re_self,hqx.2]
  simp

private theorem exact_raw (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ)
    (h : Read ρ ψ) (ν : ℕ) (C : FlatConnection K) (hex : BoundedExact ν C)
    (u : Raw K) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ (p : Complement K) i, ‖u p (patchedConeFrame K (ν : ℝ) 1 p i)‖ ≤ B)
    (hloc : ∀ p : Complement K, ∃ X : Complement K → ℍ, ∀ᶠ q in 𝓝 p,
      Smooth X q ∧ (X q).re = 0 ∧ ∀ v, D (readFlat ψ C) X q v = u q v) :
    ∃ X : Complement K → ℍ, ContMDiff (𝓡 3) 𝓘(ℝ,ℍ) ∞ X ∧
      (∀ p, (X p).re = 0) ∧ D (readFlat ψ C) X = u := by
  have hρ : ∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A ∧ (ψ A).re = 0 := by
    rcases h with ⟨_,_,_,_,_,_,_,_,_,hρ,_⟩
    exact hρ
  have hsec (p : Complement K) : ∃ s : Sec K, ∀ᶠ q in 𝓝 p, ∀ v, grad ψ C s q v = u q v := by
    obtain ⟨X,hX⟩ := hloc p
    obtain ⟨s,hs⟩ := imaginary_germ ρ ψ h X p (hX.mono fun _ hq => ⟨hq.1,hq.2.1⟩)
    refine ⟨s, ?_⟩
    filter_upwards [hX,hs.eventuallyEq_nhds] with q hq he
    intro v
    rw [read_native ρ ψ h C s,← hq.2.2 v]
    unfold D
    rw [mvfderiv_eq_of_eventuallyEq (𝓡 3) he,he.eq_of_nhds]
  obtain ⟨s,hs⟩ := local_gradients_are_exact ρ ψ (fun A hA => (hρ A hA).1)
    ν C hex u B hB hb hsec
  exact ⟨field ψ s,field_smooth ψ s,fun p => (hρ _ (s p).property).2,
    (read_native ρ ψ h C s).symm.trans hs⟩

theorem flat_and_exact_germs :
  ∀ {K : Representative} (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), (
      (∀ q : ℍ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ A : Matrix2, ψ A = ⟨(A 0 0).re,(A 0 0).im,(A 0 1).re,(A 0 1).im⟩) ∧
      ρ 1 = 1 ∧ (∀ q, ψ (ρ q) = q) ∧ (∀ q r, ρ (q*r) = ρ q * ρ r) ∧
      (∀ q, ρ (star q) = star (ρ q)) ∧
      (∀ q, (ρ q).det = ((Quaternion.normSq q : ℝ) : ℂ)) ∧
      (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ Quaternion.normSq q = 1) ∧
      (∀ q, ρ q ∈ su2 ↔ q.re = 0) ∧
      (∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A ∧ (ψ A).re = 0) ∧
      (∀ g : SU2, ρ (ψ g.val) = g.val ∧ Quaternion.normSq (ψ g.val) = 1 ∧
        ψ (g⁻¹ : SU2).val = star (ψ g.val))
    ) →
    (∀ c : (p : Complement K) → TangentSpace (𝓡 3) p → ℍ,
      (∀ p, ∃ C : FlatConnection K, ∀ᶠ q in 𝓝 p, ∀ v, ψ (C.val.val q v) = c q v) →
      ∃ C : FlatConnection K, (fun p v => ψ (C.val.val p v)) = c) ∧
    (∀ (J : FlatConnection K) (V : Complement K → ℍ) (p : Complement K),
      (∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 3) 𝓘(ℝ,ℍ) ∞ V q ∧ ‖V q‖ = 1) →
      ∃ C : FlatConnection K, ∀ᶠ q in 𝓝 p, ∀ v,
        ψ (C.val.val q v) = star (V q) * (mvfderiv (𝓡 3) V q v + ψ (J.val.val q v) * V q)) ∧
    ∀ (ν : ℕ) (C : FlatConnection K),
    (∀ (α : complementOriginalClosedOneForms K C.val.val C.val.property.1) (B : ℝ),
      (∀ p : Complement K,
        ‖(WithLp.toLp 2 (fun i => (originalPhysicalExtended K α.val).2 p
          (patchedConeFrame K (ν : ℝ) 1 p i)) : PiLp 2 (fun _ : Fin 3 => HilbertSU2))‖ ≤ B) →
      ∃ f : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2),
        complementOriginalSmoothD0 K C.val.val C.val.property.1 C.val.property.2 f = α.val) →
    ∀ (u : (p : Complement K) → TangentSpace (𝓡 3) p → ℍ) (b : ℝ), 0 ≤ b →
    (∀ (p : Complement K) i, ‖u p (patchedConeFrame K (ν : ℝ) 1 p i)‖ ≤ b) →
    (∀ p : Complement K, ∃ X : Complement K → ℍ, ∀ᶠ q in 𝓝 p,
      ContMDiffAt (𝓡 3) 𝓘(ℝ,ℍ) ∞ X q ∧ (X q).re = 0 ∧ ∀ v,
      mvfderiv (𝓡 3) X q v + ψ (C.val.val q v) * X q - X q * ψ (C.val.val q v) = u q v) →
    ∃ X : Complement K → ℍ, ContMDiff (𝓡 3) 𝓘(ℝ,ℍ) ∞ X ∧
      (∀ p, (X p).re = 0) ∧
      (fun p v => mvfderiv (𝓡 3) X p v + ψ (C.val.val p v) * X p - X p * ψ (C.val.val p v)) = u := by
  intro K ρ ψ h
  have hr : ∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A := by
    obtain ⟨_,_,_,_,_,_,_,_,_,ha,_⟩ := h
    exact fun A hA => (ha A hA).1
  exact ⟨flat_of_germs ρ ψ hr, local_flat ρ ψ h, exact_raw ρ ψ h⟩

private theorem checkedExpected :
  ∀ {K : Representative} (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), (
      (∀ q : ℍ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ A : Matrix2, ψ A = ⟨(A 0 0).re,(A 0 0).im,(A 0 1).re,(A 0 1).im⟩) ∧
      ρ 1 = 1 ∧ (∀ q, ψ (ρ q) = q) ∧ (∀ q r, ρ (q*r) = ρ q * ρ r) ∧
      (∀ q, ρ (star q) = star (ρ q)) ∧
      (∀ q, (ρ q).det = ((Quaternion.normSq q : ℝ) : ℂ)) ∧
      (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ Quaternion.normSq q = 1) ∧
      (∀ q, ρ q ∈ su2 ↔ q.re = 0) ∧
      (∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A ∧ (ψ A).re = 0) ∧
      (∀ g : SU2, ρ (ψ g.val) = g.val ∧ Quaternion.normSq (ψ g.val) = 1 ∧
        ψ (g⁻¹ : SU2).val = star (ψ g.val))
    ) →
    (∀ c : (p : Complement K) → TangentSpace (𝓡 3) p → ℍ,
      (∀ p, ∃ C : FlatConnection K, ∀ᶠ q in 𝓝 p, ∀ v, ψ (C.val.val q v) = c q v) →
      ∃ C : FlatConnection K, (fun p v => ψ (C.val.val p v)) = c) ∧
    (∀ (J : FlatConnection K) (V : Complement K → ℍ) (p : Complement K),
      (∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 3) 𝓘(ℝ,ℍ) ∞ V q ∧ ‖V q‖ = 1) →
      ∃ C : FlatConnection K, ∀ᶠ q in 𝓝 p, ∀ v,
        ψ (C.val.val q v) = star (V q) * (mvfderiv (𝓡 3) V q v + ψ (J.val.val q v) * V q)) ∧
    ∀ (ν : ℕ) (C : FlatConnection K),
    (∀ (α : complementOriginalClosedOneForms K C.val.val C.val.property.1) (B : ℝ),
      (∀ p : Complement K,
        ‖(WithLp.toLp 2 (fun i => (originalPhysicalExtended K α.val).2 p
          (patchedConeFrame K (ν : ℝ) 1 p i)) : PiLp 2 (fun _ : Fin 3 => HilbertSU2))‖ ≤ B) →
      ∃ f : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2),
        complementOriginalSmoothD0 K C.val.val C.val.property.1 C.val.property.2 f = α.val) →
    ∀ (u : (p : Complement K) → TangentSpace (𝓡 3) p → ℍ) (b : ℝ), 0 ≤ b →
    (∀ (p : Complement K) i, ‖u p (patchedConeFrame K (ν : ℝ) 1 p i)‖ ≤ b) →
    (∀ p : Complement K, ∃ X : Complement K → ℍ, ∀ᶠ q in 𝓝 p,
      ContMDiffAt (𝓡 3) 𝓘(ℝ,ℍ) ∞ X q ∧ (X q).re = 0 ∧ ∀ v,
      mvfderiv (𝓡 3) X q v + ψ (C.val.val q v) * X q - X q * ψ (C.val.val q v) = u q v) →
    ∃ X : Complement K → ℍ, ContMDiff (𝓡 3) 𝓘(ℝ,ℍ) ∞ X ∧
      (∀ p, (X p).re = 0) ∧
      (fun p v => mvfderiv (𝓡 3) X p v + ψ (C.val.val p v) * X p - X p * ψ (C.val.val p v)) = u := flat_and_exact_germs

end KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
