import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalDerivativeComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCompactHomology
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasPositiveStereographicVolume
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereIntegralHomologyAtActualPoint

noncomputable section
open Set Manifold MeasureTheory CategoryTheory DifferentialGeometry.Topology
open scoped Manifold ContDiff InnerProductSpace Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasCoherentIntegralOrientation


open Filter
open scoped _root_.Topology BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B819:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0b497d4f73fe_B819_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin (3 + 1))
private abbrev S3 := ↥(Metric.sphere (0 : E4) 1)

private def translateZero (x : E3) : C(E3, E3) := ⟨fun y => y - x, continuous_id.sub continuous_const⟩
private def translateCenter (c x : E3) : C(E3, E3) :=
  ⟨fun y => y + (c - x), continuous_id.add continuous_const⟩

private theorem translateZero_mapsTo (x : E3) :
    MapsTo (translateZero x) ({x}ᶜ : Set E3) ({(0 : E3)}ᶜ : Set E3) :=
  fun _ hz => sub_ne_zero.mpr hz

private theorem translateCenter_mapsTo (c x : E3) :
    MapsTo (translateCenter c x) ({x}ᶜ : Set E3) ({c}ᶜ : Set E3) := by
  intro y hy h
  apply hy
  change y + (c - x) = c at h
  change y = x
  have hh := congrArg (fun z : E3 => z - (c - x)) h
  simpa only [add_sub_cancel_right, sub_sub_cancel] using hh

private def toOrigin (x : E3) : integralLocalHomology 3 x →ₗ[ℤ] integralLocalHomology 3 (0 : E3) :=
  integralRelativeHomologyMap 3 (translateZero x) (translateZero_mapsTo x)

private def inChart {X : Type} [TopologicalSpace X] [T1Space X]
    (g : OpenPartialHomeomorph X E3) (p : X) (hp : p ∈ g.source) :
    integralLocalHomology 3 p →ₗ[ℤ] integralLocalHomology 3 (0 : E3) :=
  (toOrigin (g p)).comp (integralLocalHomologyOpenPartialHomeomorphIso 3 g p hp).hom.hom

private def absoluteInChart {X : Type} [TopologicalSpace X] [T1Space X]
    (g : OpenPartialHomeomorph X E3) (p : X) (hp : p ∈ g.source) :
    integralSingularHomology 3 X →ₗ[ℤ] integralLocalHomology 3 (0 : E3) :=
  (inChart g p hp).comp (integralAbsoluteToRelative 3 ({p}ᶜ : Set X))

private theorem complement_restrict {X : Type} {K : Set X} {p : X} (hp : p ∈ K) :
    Kᶜ ⊆ ({p}ᶜ : Set X) :=
  fun _ hz h => hz (h.symm ▸ hp)

private theorem translation_comp (c x : E3) :
    (toOrigin c).comp (integralRelativeHomologyMap 3 (translateCenter c x)
      (translateCenter_mapsTo c x)) = toOrigin x := by
  unfold toOrigin
  rw [← integralRelativeHomologyMap_comp]
  have h : (translateZero c).comp (translateCenter c x) = translateZero x := by
    apply ContinuousMap.ext
    intro y
    change (y + (c - x)) - c = y - x
    abel
  congr 1

private theorem normalized_closed_ball_restriction (c : E3) (r : ℝ)
    (y : E3) (hy : y ∈ Metric.closedBall c r) (hc : c ∈ Metric.closedBall c r) :
    (toOrigin y).comp (integralRelativeHomologyMap 3 (ContinuousMap.id E3)
      (complement_restrict hy)) =
      (toOrigin c).comp (integralRelativeHomologyMap 3 (ContinuousMap.id E3)
        (complement_restrict hc)) := by
  have hBall :
      (integralRelativeHomologyMap 3 (translateCenter c y) (translateCenter_mapsTo c y)).comp
        (integralRelativeHomologyMap 3 (ContinuousMap.id E3) (complement_restrict hy)) =
      integralRelativeHomologyMap 3 (ContinuousMap.id E3) (complement_restrict hc) :=
    integralRelativeHomologyMap_closedBall_translation 3 c r y hy
  rw [← translation_comp c y, LinearMap.comp_assoc, hBall]

private theorem chart_value_over_closed_ball {X : Type} [TopologicalSpace X] [T2Space X]
    (g : OpenPartialHomeomorph X E3) (c : E3) (r : ℝ)
    (hL : Metric.closedBall c r ⊆ g.target)
    (p : X) (hp : p ∈ g.symm '' Metric.closedBall c r) (hpS : p ∈ g.source)
    (hpL : g p ∈ Metric.closedBall c r) (hc : c ∈ Metric.closedBall c r) :
    absoluteInChart g p hpS =
      ((toOrigin c).comp (integralRelativeHomologyMap 3 (ContinuousMap.id E3)
        (complement_restrict hc))).comp
        ((integralRelativeHomologyOpenPartialHomeomorphIso 3 g (Metric.closedBall c r)
          (isCompact_closedBall c r) hL).hom.hom.comp
            (integralAbsoluteToRelative 3 (g.symm '' Metric.closedBall c r)ᶜ)) := by
  let L := Metric.closedBall c r
  let K := g.symm '' L
  let J := (integralRelativeHomologyOpenPartialHomeomorphIso 3 g L
    (isCompact_closedBall c r) hL).hom.hom
  have hAbs : integralAbsoluteToRelative 3 ({p}ᶜ : Set X) =
      (integralRelativeHomologyMap 3 (ContinuousMap.id X) (complement_restrict hp)).comp
        (integralAbsoluteToRelative 3 Kᶜ) := by
    simpa only [integralSingularHomologyMap_id, LinearMap.comp_id] using
      integralAbsoluteToRelative_natural 3 (ContinuousMap.id X) (complement_restrict hp)
  have hSq :
      (integralLocalHomologyOpenPartialHomeomorphIso 3 g p hpS).hom.hom.comp
        (integralRelativeHomologyMap 3 (ContinuousMap.id X) (complement_restrict hp)) =
      (integralRelativeHomologyMap 3 (ContinuousMap.id E3) (complement_restrict hpL)).comp J :=
    integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction 3 g L
      (isCompact_closedBall c r) hL p hp
  apply LinearMap.ext
  intro z
  have h₁ := LinearMap.congr_fun hAbs z
  have h₂ := LinearMap.congr_fun hSq (integralAbsoluteToRelative 3 Kᶜ z)
  have h₃ := LinearMap.congr_fun (normalized_closed_ball_restriction c r (g p) hpL hc)
    (J (integralAbsoluteToRelative 3 Kᶜ z))
  calc
    _ = toOrigin (g p) ((integralLocalHomologyOpenPartialHomeomorphIso 3 g p hpS).hom.hom
        (integralAbsoluteToRelative 3 ({p}ᶜ : Set X) z)) := rfl
    _ = toOrigin (g p) ((integralLocalHomologyOpenPartialHomeomorphIso 3 g p hpS).hom.hom
        ((integralRelativeHomologyMap 3 (ContinuousMap.id X) (complement_restrict hp))
          (integralAbsoluteToRelative 3 Kᶜ z))) := by rw [h₁]; rfl
    _ = toOrigin (g p) ((integralRelativeHomologyMap 3 (ContinuousMap.id E3)
        (complement_restrict hpL)) (J (integralAbsoluteToRelative 3 Kᶜ z))) :=
      congrArg (toOrigin (g p)) h₂
    _ = _ := h₃

private theorem constant_in_one_chart
    (e : OpenPartialHomeomorph E3 S3) (he : e.source = univ)
    (p q : S3) (hp : p ∈ e.target) (hq : q ∈ e.target) :
    absoluteInChart e.symm p hp = absoluteInChart e.symm q hq := by
  have hSource (x : E3) : x ∈ e.source := he.symm ▸ mem_univ x
  let V (x : E3) := absoluteInChart e.symm (e x) (e.map_source (hSource x))
  have hV : IsLocallyConstant V := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [Metric.ball_mem_nhds x (zero_lt_one : (0 : ℝ) < 1)] with y hy
    have hL : Metric.closedBall x 1 ⊆ e.symm.target := fun z _ => hSource z
    have hc : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
    have hBall (z : E3) (hz : z ∈ Metric.closedBall x 1) : e z ∈
        e.symm.symm '' Metric.closedBall x 1 := ⟨z, hz, rfl⟩
    have hm (z : E3) (hz : z ∈ Metric.closedBall x 1) :
        e.symm (e z) ∈ Metric.closedBall x 1 := by rwa [e.left_inv (hSource z)]
    exact (chart_value_over_closed_ball e.symm x 1 hL (e y)
      (hBall y (Metric.ball_subset_closedBall hy)) (e.map_source (hSource y))
      (hm y (Metric.ball_subset_closedBall hy)) hc).trans
      (chart_value_over_closed_ball e.symm x 1 hL (e x) (hBall x hc)
        (e.map_source (hSource x)) (hm x hc) hc).symm
  have hv (z : S3) (hz : z ∈ e.target) : V (e.symm z) = absoluteInChart e.symm z hz := by
    unfold V
    congr 1
    exact e.right_inv hz
  exact (hv p hp).symm.trans ((hV.apply_eq_of_preconnectedSpace (e.symm p) (e.symm q)).trans (hv q hq))

run_cmd recordBoundary "ABSOLUTE_CLASS_LOCALLY_CONSTANT_IN_ACTUAL_CHART"

private abbrev chartBasis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private def frameMatrix (p : E4) (D : E3 →L[ℝ] E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => Fin.cases p (fun k : Fin 3 => D (chartBasis k)) j i

private theorem frameMatrix_comp_det (p : E4) (D : E3 →L[ℝ] E4) (T : E3 →L[ℝ] E3) :
    (frameMatrix p (D.comp T)).det = (frameMatrix p D).det * LinearMap.det T.toLinearMap := by
  classical
  let M := LinearMap.toMatrix chartBasis chartBasis T.toLinearMap
  let K : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (fun i j => Fin.cases (Fin.cases 1 (fun _ : Fin 3 => 0) j)
      (fun l : Fin 3 => Fin.cases 0 (fun k : Fin 3 => M l k) j) i)
  let e : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSumFinEquiv
  have hr (i : Fin 3) : e (Sum.inr i) = i.succ := by
    rw [show e (Sum.inr i) = Fin.natAdd 1 i from finSumFinEquiv_apply_right i]
    apply Fin.ext
    exact Nat.add_comm _ _
  have hl (i : Fin 1) : e (Sum.inl i) = 0 := by
    rw [Fin.eq_zero i]
    rfl
  have hReindex : Matrix.reindex e.symm e.symm K =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 M := by
    ext i j
    cases i <;> cases j
    · simp [Matrix.reindex_apply, hl, K, Fin.eq_zero]
    · simp [Matrix.reindex_apply, hl, hr, K]
    · simp [Matrix.reindex_apply, hl, hr, K]
    · simp [Matrix.reindex_apply, hr, K]
  have hKdet : K.det = LinearMap.det T.toLinearMap := by
    rw [← Matrix.det_reindex_self e.symm K, hReindex, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul, LinearMap.det_toMatrix]
  have hMatrix : frameMatrix p (D.comp T) = frameMatrix p D * K := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, K, frameMatrix]
    · have hsum : (∑ l, M l k • chartBasis l) = T.toLinearMap (chartBasis k) := by
        simp only [M, LinearMap.toMatrix_apply]
        exact chartBasis.sum_repr (T.toLinearMap (chartBasis k))
      let coord : E4 →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 4 => ℝ) i
      let row := coord.comp D.toLinearMap
      have hv := congrArg row hsum
      simp only [map_sum, map_smul, smul_eq_mul] at hv
      change (∑ l, M l k * D (chartBasis l) i) = D (T (chartBasis k)) i at hv
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, K, frameMatrix, mul_comm] using hv.symm
  rw [hMatrix, Matrix.det_mul, hKdet]

run_cmd recordBoundary "ORIGINAL_OUTWARD_FRAME_DETERMINANT_MULTIPLICATION"


private theorem inChart_eq_on (g h : OpenPartialHomeomorph S3 E3) (p : S3)
    (U : Set S3) (hu : IsOpen U) (hp : p ∈ U)
    (hg : U ⊆ g.source) (hh : U ⊆ h.source) (he : EqOn g h U) :
    inChart g p (hg hp) = inChart h p (hh hp) := by
  let J := integralLocalHomologyNeighborhoodIso 3 p U hu hp
  let gU : C(U, E3) := ⟨fun z => g z, (g.continuousOn.mono hg).domRestrict⟩
  let hU : C(U, E3) := ⟨fun z => h z, (h.continuousOn.mono hh).domRestrict⟩
  let A : Set U := ({⟨p,hp⟩} : Set U)ᶜ
  have hgU : MapsTo gU A ({g p}ᶜ : Set E3) :=
    fun z hz heq => hz (Subtype.ext (g.injOn (hg z.property) (hg hp) heq))
  have hhU : MapsTo hU A ({h p}ᶜ : Set E3) :=
    fun z hz heq => hz (Subtype.ext (h.injOn (hh z.property) (hh hp) heq))
  have hgT : (inChart g p (hg hp)).comp J.hom.hom =
      integralRelativeHomologyMap 3 ((translateZero (g p)).comp gU)
        ((translateZero_mapsTo (g p)).comp hgU) := by
    unfold inChart
    rw [LinearMap.comp_assoc]
    rw [integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood 3 g p U hu hp hg,
      toOrigin, ← integralRelativeHomologyMap_comp]
  have hhT : (inChart h p (hh hp)).comp J.hom.hom =
      integralRelativeHomologyMap 3 ((translateZero (h p)).comp hU)
        ((translateZero_mapsTo (h p)).comp hhU) := by
    unfold inChart
    rw [LinearMap.comp_assoc]
    rw [integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood 3 h p U hu hp hh,
      toOrigin, ← integralRelativeHomologyMap_comp]
  have heq : (translateZero (g p)).comp gU = (translateZero (h p)).comp hU := by
    apply ContinuousMap.ext
    intro z
    change g z - g p = h z - h p
    rw [he z.property, he hp]
  have hm : (inChart g p (hg hp)).comp J.hom.hom =
      (inChart h p (hh hp)).comp J.hom.hom := by
    rw [hgT, hhT]
    congr 1
  apply LinearMap.ext
  intro z
  have hJ : J.hom.hom (J.toLinearEquiv.symm z) = z := J.toLinearEquiv.apply_symm_apply z
  have hv := LinearMap.congr_fun hm (J.toLinearEquiv.symm z)
  simpa only [LinearMap.comp_apply, hJ] using hv

private theorem transition_differentiable
    (e f : OpenPartialHomeomorph E3 S3)
    (he : ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ e)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, E3) ∞ f.symm f.target)
    (x : E3) (hx : x ∈ (e.trans f.symm).source) :
    DifferentiableAt ℝ (e.trans f.symm) x := by
  have hfx : e x ∈ f.target := hx.2
  have hAt := (hf (e x) hfx).contMDiffAt (f.open_target.mem_nhds hfx)
  exact (hAt.comp x (he x)).contDiffAt.differentiableAt (by simp)

private theorem positive_transition_agrees
    (e f : OpenPartialHomeomorph E3 S3) (P Q : E3 → E4)
    (hP : ∀ x, (e x : E4) = P x) (hQ : ∀ x, (f x : E4) = Q x)
    (he : ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ e)
    (hf : ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ f)
    (heI : ContMDiffOn (𝓡 3) 𝓘(ℝ, E3) ∞ e.symm e.target)
    (hfI : ContMDiffOn (𝓡 3) 𝓘(ℝ, E3) ∞ f.symm f.target)
    (hPosP : ∀ x, 0 < (frameMatrix (P x) (fderiv ℝ P x)).det)
    (hPosQ : ∀ x, 0 < (frameMatrix (Q x) (fderiv ℝ Q x)).det)
    (p : S3) (hp : p ∈ e.target) (hq : p ∈ f.target) :
    absoluteInChart e.symm p hp = absoluteInChart f.symm p hq := by
  let T := e.trans f.symm
  let a := e.symm p
  have ha : a ∈ T.source := by
    refine ⟨e.map_target hp, ?_⟩
    change e (e.symm p) ∈ f.target
    rwa [e.right_inv hp]
  have hD := transition_differentiable e f he hfI a ha
  have hD' : DifferentiableAt ℝ T.symm (T a) :=
    transition_differentiable f e hf heI (T a) (T.map_source ha)
  have hQDiff : DifferentiableAt ℝ Q (T a) := by
    have hCo : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ (fun z : S3 => (z : E4)) := contMDiff_coe_sphere
    have hEq : Q = fun x => (f x : E4) := funext fun x => (hQ x).symm
    rw [hEq]
    exact ((hCo.comp hf) (T a)).contDiffAt.differentiableAt (by simp)
  have hgerm : (Q ∘ T) =ᶠ[𝓝 a] P := by
    filter_upwards [T.open_source.mem_nhds ha] with z hz
    have hz' : e z ∈ f.target := hz.2
    change Q (f.symm (e z)) = P z
    rw [← hQ, f.right_inv hz', hP]
  have hBase : Q (T a) = P a := hgerm.eq_of_nhds
  have hChain : fderiv ℝ P a = (fderiv ℝ Q (T a)).comp (fderiv ℝ T a) :=
    hgerm.fderiv_eq.symm.trans (fderiv_comp a hQDiff hD)
  have hdet : 0 < (fderiv ℝ T a).toLinearMap.det := by
    have h := hPosP a
    rw [hChain, ← hBase, frameMatrix_comp_det] at h
    exact pos_of_mul_pos_right h (hPosQ (T a)).le
  have hLocal :
      (toOrigin (T a)).comp (integralLocalHomologyOpenPartialHomeomorphIso 3 T a ha).hom.hom =
        toOrigin a := by
    have hn (n : ℕ) (hdim : Module.finrank ℝ E3 = n) :
        (integralRelativeHomologyMap n (translateZero (T a)) (translateZero_mapsTo (T a))).comp
          (integralLocalHomologyOpenPartialHomeomorphIso n T a ha).hom.hom =
        integralRelativeHomologyMap n (translateZero a) (translateZero_mapsTo a) := by
      subst n
      have heq := integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign T a ha hD hD'
      simp only [sign_pos hdet, SignType.coe_one, one_smul] at heq
      exact heq
    exact hn 3 (by simp [E3])
  let U := e.target ∩ f.target
  let g := e.symm.trans T
  have hU : IsOpen U := e.open_target.inter f.open_target
  have hpU : p ∈ U := ⟨hp,hq⟩
  have hg : U ⊆ g.source := by
    intro z hz
    refine ⟨hz.1, e.map_target hz.1, ?_⟩
    change e (e.symm z) ∈ f.target
    rw [e.right_inv hz.1]
    exact hz.2
  have hfU : U ⊆ f.symm.source := inter_subset_right
  have hgf : EqOn g f.symm U := by
    intro z hz
    change f.symm (e (e.symm z)) = f.symm z
    rw [e.right_inv hz.1]
  have hTrans : inChart g p (hg hpU) = inChart e.symm p hp := by
    unfold inChart
    rw [integralLocalHomologyOpenPartialHomeomorphIso_trans 3 e.symm T p hp ha]
    change (toOrigin (T a)).comp
        ((integralLocalHomologyOpenPartialHomeomorphIso 3 T a ha).hom.hom.comp
          (integralLocalHomologyOpenPartialHomeomorphIso 3 e.symm p hp).hom.hom) = _
    rw [← LinearMap.comp_assoc, hLocal]
  have hMaps := hTrans.symm.trans (inChart_eq_on g f.symm p U hU hpU hg hfU hgf)
  exact congrArg (fun F => F.comp (integralAbsoluteToRelative 3 ({p}ᶜ : Set S3))) hMaps

run_cmd recordBoundary "POSITIVE_TRANSITION_SAME_NORMALIZED_LOCAL_HOMOLOGY"

private def normalized_chart_equiv (e : OpenPartialHomeomorph E3 S3) (p : S3)
    (hp : p ∈ e.target) : integralSingularHomology 3 S3 ≃ₗ[ℤ] integralLocalHomology 3 (0 : E3) := by
  let E := (OriginalQuaternionSphereIntegralHomologyAtActualPoint.the_original_quaternion_sphere_integral_h3_is_its_actual_point_relative_h3 p).1.some
  let _ : ContractibleSpace ↥(({p} : Set S3)ᶜ) := E.contractibleSpace
  let x := e.symm p
  let T := integralRelativeHomologyHomeomorphIso 3 (Homeomorph.subRight x)
    ({x}ᶜ : Set E3) ({(0 : E3)}ᶜ : Set E3) (translateZero_mapsTo x)
    (fun z hz h => hz (add_right_cancel (h.trans (zero_add x).symm)))
  exact (((integralAbsoluteToRelativeIsoOfContractible 1 ({p}ᶜ : Set S3)).toLinearEquiv).trans
    (integralLocalHomologyOpenPartialHomeomorphIso 3 e.symm p hp).toLinearEquiv).trans T.toLinearEquiv

private theorem normalized_chart_equiv_map (e : OpenPartialHomeomorph E3 S3) (p : S3)
    (hp : p ∈ e.target) : (normalized_chart_equiv e p hp).toLinearMap = absoluteInChart e.symm p hp := rfl

run_cmd recordBoundary "ACTUAL_ABSOLUTE_TO_FIXED_ORIGIN_RELATIVE_EQUIV"

theorem the_original_quaternion_sphere_has_coherent_integral_orientation :
let E3 := EuclideanSpace ℝ (Fin 3);
let E4 := EuclideanSpace ℝ (Fin (3 + 1));
let S := ↥(Metric.sphere (0 : E4) 1);
let σ := (volume : Measure E4).toSphere;
let scale := fun x : E3 => 2 / (1 + ‖x‖ ^ 2);
let pole := fun c : Bool => if c then (1 : ℝ) else -1;
let A₀ := fun x : E3 =>
  (WithLp.toLp 2 (Fin.cases ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2))
    (fun i : Fin 3 => scale x * x i)) : E4);
let A := fun (c : Bool) (x : E3) =>
  if c then (WithLp.toLp 2 (fun i : Fin 4 => if i = 0 ∨ i = 1 then -A₀ x i else A₀ x i) : E4)
  else A₀ x;
let b := fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : E3);
let d := fun (c : Bool) (x : E3) (i : Fin 3) => fderiv ℝ (A c) x (b i);
∃ e : Bool → OpenPartialHomeomorph E3 S,
  (∀ c : Bool,
    let e := e c;
    e.source = Set.univ ∧ e.target = {u : S | (u : E4) 0 ≠ pole c} ∧
    (∀ x : E3, (e x : E4) = A c x) ∧
    ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ e ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ, E3) ∞ e.symm e.target ∧
    (∀ x : E3,
      (Matrix.of (fun i j : Fin 4 => (Fin.cases (motive := fun _ => E4) (A c x) (d c x) j) i) :
        Matrix (Fin 4) (Fin 4) ℝ).det = (scale x)^3) ∧
    Measure.map e ((volume : Measure E3).withDensity (fun x => ENNReal.ofReal ((scale x)^3))) = σ) ∧
  ∃ (q : integralSingularHomology 3 S ≃ₗ[ℤ] ℤ)
    (r : integralLocalHomology 3 (0 : E3) ≃ₗ[ℤ] ℤ),
    ∀ (c : Bool) (p : S) (hp : p ∈ (e c).target),
      let x := (e c).symm p;
      let tp : MapsTo (Homeomorph.subRight x) ({x}ᶜ : Set E3) ({(0 : E3)}ᶜ : Set E3) :=
        fun _ hz => sub_ne_zero.mpr hz;
      (integralRelativeHomologyMap 3 (⟨fun y : E3 => y - x, continuous_id.sub continuous_const⟩ : ContinuousMap E3 E3) tp).comp
        (((integralLocalHomologyOpenPartialHomeomorphIso 3 (e c).symm p hp).hom.hom).comp
          (integralAbsoluteToRelative 3 ({p}ᶜ : Set S))) =
        r.symm.toLinearMap.comp q.toLinearMap
:= by
  classical
  intro E3 E4 S σ scale pole A₀ A b d
  choose e he using OriginalQuaternionSphereHasPositiveStereographicVolume.the_original_quaternion_sphere_has_its_positive_stereographic_volume
  refine ⟨e, he, ?_⟩
  let p₀ : S := ⟨EuclideanSpace.single (1 : Fin 4) (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (PiLp.norm_single 2 (fun _ : Fin 4 => ℝ) (1 : Fin 4) (1 : ℝ)).trans norm_one⟩
  have hp₀Coord : (p₀ : E4) 0 = 0 := by
    change EuclideanSpace.single (1 : Fin 4) (1 : ℝ) (0 : Fin 4) = 0
    simp
  have hp₀ (c : Bool) : p₀ ∈ (e c).target := by
    rw [(he c).2.1]
    change (p₀ : E4) 0 ≠ pole c
    rw [hp₀Coord]
    cases c <;> norm_num [pole]
  have hNormPos (c : Bool) (x : E3) :
      0 < (frameMatrix (A c x) (fderiv ℝ (A c) x)).det := by
    have h := (he c).2.2.2.2.2.1 x
    have hA : (frameMatrix (A c x) (fderiv ℝ (A c) x)).det = (scale x)^3 := by
      have hb (i : Fin 3) : chartBasis i = b i := EuclideanSpace.basisFun_apply (Fin 3) ℝ i
      unfold frameMatrix
      simp_rw [hb]
      exact h
    rw [hA]
    exact pow_pos (div_pos (by norm_num) (by positivity)) 3
  have hCommon : absoluteInChart (e false).symm p₀ (hp₀ false) =
      absoluteInChart (e true).symm p₀ (hp₀ true) :=
    positive_transition_agrees (e false) (e true) (A false) (A true)
      (he false).2.2.1 (he true).2.2.1
      (he false).2.2.2.1 (he true).2.2.2.1
      (he false).2.2.2.2.1 (he true).2.2.2.2.1
      (hNormPos false) (hNormPos true) p₀ (hp₀ false) (hp₀ true)
  let r : integralLocalHomology 3 (0 : E3) ≃ₗ[ℤ] ℤ :=
    integralEuclideanLocalTopZeroEquiv E3 1 (by simp [E3])
  let q := (normalized_chart_equiv (e false) p₀ (hp₀ false)).trans r
  refine ⟨q, r, ?_⟩
  intro c p hp x tp
  change absoluteInChart (e c).symm p hp = r.symm.toLinearMap.comp q.toLinearMap
  rw [constant_in_one_chart (e c) (he c).1 p p₀ hp (hp₀ c)]
  have hbase : absoluteInChart (e false).symm p₀ (hp₀ false) =
      r.symm.toLinearMap.comp q.toLinearMap := by
    rw [← normalized_chart_equiv_map]
    apply LinearMap.ext
    intro z
    exact (r.symm_apply_apply ((normalized_chart_equiv (e false) p₀ (hp₀ false)) z)).symm
  cases c
  · exact hbase
  · exact hCommon.symm.trans hbase

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasCoherentIntegralOrientation
