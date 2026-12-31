import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalDerivativeComparison
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasPositiveStereographicVolume

noncomputable section
open Set Manifold MeasureTheory CategoryTheory DifferentialGeometry.Topology
open scoped Manifold ContDiff InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereLocalIntegralMapHasItsJacobianSign

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B826:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_dcea5536aadc_B826_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B826" then
    IO.FS.withFile "B826_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open Filter
open scoped BigOperators _root_.Topology

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Z := EuclideanSpace ℝ (Fin 3)
private abbrev sphere := Metric.sphere (0 : X) 1
private abbrev S := ↥sphere
private abbrev b (i : Fin 4) : X := EuclideanSpace.single i (1 : ℝ)
private abbrev c (i : Fin 3) : Z := EuclideanSpace.single i (1 : ℝ)
private abbrev hscale (z : Z) : ℝ := 2 / (1 + ‖z‖ ^ 2)
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev D (F : X → X) (x : X) : ℝ :=
  (Matrix.of (fun i j : Fin 4 => (fderiv ℝ F x (b j)) i + F x i * x j)).det

private abbrev ambient (e : OpenPartialHomeomorph Z S) (z : Z) : X := (e z : S)
private abbrev columns (x : X) (v : Fin 3 → X) : M4 :=
  Matrix.of (fun i j : Fin 4 => (Fin.cases (motive := fun _ => X) x v j) i)

private structure PositiveChart where
  e : OpenPartialHomeomorph Z S
  smooth : ContMDiff 𝓘(ℝ, Z) (𝓡 3) ∞ e
  smoothInv : ContMDiffOn (𝓡 3) 𝓘(ℝ, Z) ∞ e.symm e.target
  determinant : ∀ z, (columns (ambient e z) (fun i => fderiv ℝ (ambient e) z (c i))).det =
    hscale z ^ 3

private theorem PositiveChart.ambient_smooth (C : PositiveChart) : ContDiff ℝ ∞ (ambient C.e) :=
  ((contMDiff_coe_sphere (m := ∞) (n := 3) (E := X)).comp C.smooth).contDiff

private theorem scale_pos (z : Z) : 0 < hscale z := by positivity

private theorem chart_coord_smooth (C T : PositiveChart) {f : S → S}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) :
    ContDiffOn ℝ ∞ (fun z => T.e.symm (f (C.e z))) ((f ∘ C.e) ⁻¹' T.e.target) :=
  (T.smoothInv.comp (hf.comp C.smooth).contMDiffOn (fun _ hz => hz)).contDiffOn

private theorem sum_basis₄ (v : X) : (∑ i : Fin 4, v i • b i) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, b] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem sum_basis₃ (v : Z) : (∑ i : Fin 3, v i • c i) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v

private theorem dot_exact (u v : X) : (∑ i : Fin 4, u i * v i) = inner ℝ u v := by
  calc
    _ = inner ℝ u (∑ i : Fin 4, v i • b i) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [real_inner_smul_right, b, EuclideanSpace.inner_single_right, mul_comm]
    _ = _ := by rw [sum_basis₄]

private theorem tangent_to_unit_sphere {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set Y} (hO : IsOpen O) {g : Y → X} {x : Y} (hx : x ∈ O)
    (hg : DifferentiableAt ℝ g x) (hs : MapsTo g O sphere) (v : Y) :
    inner ℝ (g x) (fderiv ℝ g x v) = 0 := by
  have hGerm : (fun z => ‖g z‖ ^ 2) =ᶠ[𝓝 x] fun _ : Y => (1 : ℝ) := by
    filter_upwards [hO.mem_nhds hx] with z hz
    simp [mem_sphere_zero_iff_norm.mp (hs hz)]
  have hD := ((hasStrictFDerivAt_norm_sq (g x)).hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => ‖g z‖ ^ 2) x = _ at hD
  have hZero : fderiv ℝ (fun _ : Y => (1 : ℝ)) x = 0 := by simp
  rw [hGerm.fderiv_eq, hZero] at hD
  have hApply := congrArg (fun L : Y →L[ℝ] ℝ => L v) hD
  simp only [zero_apply, ContinuousLinearMap.comp_apply, two_smul, add_apply] at hApply
  change 0 = inner ℝ (g x) (fderiv ℝ g x v) + inner ℝ (g x) (fderiv ℝ g x v) at hApply
  linarith [hApply]

private abbrev corrected (F : X → X) (x : X) : M4 :=
  Matrix.of fun i j => (fderiv ℝ F x (b j)) i + F x i * x j

private theorem corrected_eval (F : X → X) (x v : X) (i : Fin 4) :
    (∑ j : Fin 4, corrected F x i j * v j) = (fderiv ℝ F x v) i + F x i * inner ℝ x v := by
  let L := (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ F x)
  have h := congrArg L (sum_basis₄ v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change (∑ j : Fin 4, v j * (fderiv ℝ F x (b j)) i) = (fderiv ℝ F x v) i at h
  simp only [corrected, Matrix.of_apply, add_mul, Finset.sum_add_distrib, mul_assoc]
  rw [← Finset.mul_sum, dot_exact]
  congr 1
  simpa only [mul_comm] using h

private theorem all_tangent_det (y : X) (hy : ‖y‖ = 1) (v : Fin 4 → X)
    (hv : ∀ j, inner ℝ y (v j) = 0) :
    (Matrix.of (fun i j => (v j) i) : M4).det = 0 := by
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨fun i => y i, ?_, ?_⟩
  · intro h
    have hz : y = 0 := WithLp.ofLp_injective 2 h
    rw [hz, norm_zero] at hy
    norm_num at hy
  · funext j
    change (∑ i : Fin 4, y i * (v j) i) = 0
    rw [dot_exact, hv]

private abbrev coordMatrix (L : Z →L[ℝ] Z) : M3 :=
  Matrix.of fun i j => (L (c j)) i

private theorem det_coordMatrix (L : Z →L[ℝ] Z) :
    (coordMatrix L).det = L.det := by
  let basis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he : coordMatrix L = LinearMap.toMatrix basis basis L.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change L (c j) i = basis.repr (L (basis j)) i
    simp [basis, c, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [he, LinearMap.det_toMatrix]

private abbrev firstBlock (L : Z →L[ℝ] Z) : M4 := Matrix.of fun i j =>
  Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun k : Fin 3 => Fin.cases 0 (fun l : Fin 3 => (L (c l)) k) j) i

private theorem det_firstBlock (L : Z →L[ℝ] Z) : (firstBlock L).det = L.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [firstBlock, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  exact det_coordMatrix L

private theorem frame_product (y : X) (L : Z →L[ℝ] X) (G : Z →L[ℝ] Z) :
    columns y (fun i => L (c i)) * firstBlock G = columns y (fun i => L (G (c i))) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [columns, firstBlock]
  · have h := congrArg ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).comp L) (sum_basis₃ (G (c k)))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ l : Fin 3, (G (c k)) l * L (c l) i) = L (G (c k)) i at h
    simpa only [columns, firstBlock, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      mul_zero, zero_mul, zero_add, mul_comm] using h

private theorem column_zero_split (y v : X) (w : Fin 3 → X) :
    (columns (y + v) w).det = (columns y w).det + (columns v w).det := by
  let A := columns y w
  have h (z : X) : columns z w = A.updateCol 0 (fun i => z i) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [columns]
    · rw [Matrix.updateCol_ne (Fin.succ_ne_zero k)]
      rfl
  have hsum : (fun i : Fin 4 => (y + v) i) = (fun i : Fin 4 => y i) + (fun i : Fin 4 => v i) := rfl
  rw [h _, h y, h v, hsum, Matrix.det_updateCol_add]

private theorem chart_jacobian {O : Set X} {F : X → X} {f : S → S}
    (hO : IsOpen O) (hEq : sphere ⊆ O) (hSphere : MapsTo F O sphere)
    (hF : ContDiffOn ℝ ∞ F O) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hread : ∀ u : S, F u = (f u : X)) (C T : PositiveChart)
    (x : Z) (hx : f (C.e x) ∈ T.e.target) :
    let G := fun z => T.e.symm (f (C.e z))
    D F (C.e x) * hscale x ^ 3 = (fderiv ℝ G x).det * hscale (G x) ^ 3 := by
  intro G
  let p := ambient C.e x
  let y := ambient T.e (G x)
  let L := fderiv ℝ (ambient C.e) x
  let R := fderiv ℝ (ambient T.e) (G x)
  let J := fderiv ℝ F p
  let Q := fderiv ℝ G x
  have hpy : F p = y := (hread (C.e x)).trans (congrArg Subtype.val (T.e.right_inv hx)).symm
  have hxO : p ∈ O := hEq (C.e x).property
  have hdf : DifferentiableAt ℝ F p := ((hF p hxO).contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp)
  have hOpen : IsOpen ((f ∘ C.e) ⁻¹' T.e.target) :=
    T.e.open_target.preimage (hf.continuous.comp C.smooth.continuous)
  have hG : DifferentiableAt ℝ G x :=
    ((chart_coord_smooth C T hf x hx).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hGerm : (fun z => F (ambient C.e z)) =ᶠ[𝓝 x] fun z => ambient T.e (G z) := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact (hread (C.e z)).trans (congrArg Subtype.val (T.e.right_inv hz)).symm
  have hComp : J.comp L = R.comp Q := by
    rw [← (hdf.hasFDerivAt.comp x (C.ambient_smooth.differentiable (by simp) x).hasFDerivAt).fderiv,
      ← ((T.ambient_smooth.differentiable (by simp) (G x)).hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
    exact hGerm.fderiv_eq
  have hClm (i : Fin 3) : J (L (c i)) = R (Q (c i)) :=
    congrArg (fun D : Z →L[ℝ] X => D (c i)) hComp
  have hnorm : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp (C.e x).property
  have hynorm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp (T.e (G x)).property
  have htan (v : X) : inner ℝ y (J v) = 0 := by
    rw [← hpy]
    exact tangent_to_unit_sphere hO hxO hdf hSphere v
  have hsource (v : Z) : inner ℝ p (L v) = 0 :=
    tangent_to_unit_sphere isOpen_univ (mem_univ x)
      (C.ambient_smooth.differentiable (by simp) x) (fun z _ => (C.e z).property) v
  have hnormal : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hmatrix : corrected F p * columns p (fun i => L (c i)) =
      columns (y + J p) (fun i => J (L (c i))) := by
    ext i j
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun k => ?_) j
    · change (∑ l : Fin 4, corrected F p i l * p l) = (y + J p) i
      rw [corrected_eval, hnormal, hpy, mul_one]
      change J p i + y i = y i + J p i
      exact add_comm _ _
    · change (∑ l : Fin 4, corrected F p i l * L (c k) l) = J (L (c k)) i
      rw [corrected_eval, hsource, mul_zero, add_zero]
  have hzero : (columns (J p) (fun i => J (L (c i)))).det = 0 :=
    all_tangent_det y hynorm _ (fun j => Fin.cases (htan p) (fun i => htan (L (c i))) j)
  calc
    _ = (corrected F p * columns p (fun i => L (c i))).det := by
      rw [Matrix.det_mul, C.determinant x]
    _ = (columns y (fun i => R (Q (c i)))).det := by
      have hh : (fun i : Fin 3 => J (L (c i))) = fun i : Fin 3 => R (Q (c i)) := funext hClm
      rw [hmatrix, column_zero_split, hzero, add_zero, hh]
    _ = _ := by rw [← frame_product y R Q, Matrix.det_mul, det_firstBlock, T.determinant (G x), mul_comm]


run_cmd recordBoundary "ACTUAL_AMBIENT_JACOBIAN_AND_EXACT_POSITIVE_SCALE"

private def translateZero (x : Z) : C(Z, Z) := ⟨fun y => y - x, continuous_id.sub continuous_const⟩
private theorem translateZero_mapsTo (x : Z) :
    MapsTo (translateZero x) ({x}ᶜ : Set Z) ({(0 : Z)}ᶜ : Set Z) :=
  fun _ hz => sub_ne_zero.mpr hz

private def toOrigin (x : Z) : integralLocalHomology 3 x →ₗ[ℤ] integralLocalHomology 3 (0 : Z) :=
  integralRelativeHomologyMap 3 (translateZero x) (translateZero_mapsTo x)

private def inChart {X : Type} [TopologicalSpace X] [T1Space X]
    (g : OpenPartialHomeomorph X Z) (p : X) (hp : p ∈ g.source) :
    integralLocalHomology 3 p →ₗ[ℤ] integralLocalHomology 3 (0 : Z) :=
  (toOrigin (g p)).comp (integralLocalHomologyOpenPartialHomeomorphIso 3 g p hp).hom.hom

private theorem inChart_eq_on (g h : OpenPartialHomeomorph S Z) (p : S)
    (U : Set S) (hu : IsOpen U) (hp : p ∈ U)
    (hg : U ⊆ g.source) (hh : U ⊆ h.source) (he : EqOn g h U) :
    inChart g p (hg hp) = inChart h p (hh hp) := by
  let J := integralLocalHomologyNeighborhoodIso 3 p U hu hp
  let gU : C(U, Z) := ⟨fun z => g z, (g.continuousOn.mono hg).domRestrict⟩
  let hU : C(U, Z) := ⟨fun z => h z, (h.continuousOn.mono hh).domRestrict⟩
  let A : Set U := ({⟨p,hp⟩} : Set U)ᶜ
  have hgU : MapsTo gU A ({g p}ᶜ : Set Z) :=
    fun z hz heq => hz (Subtype.ext (g.injOn (hg z.property) (hg hp) heq))
  have hhU : MapsTo hU A ({h p}ᶜ : Set Z) :=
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

private theorem normalized_coordinate_action
    (e : OpenPartialHomeomorph Z Z) (x : Z) (hx : x ∈ e.source)
    (he : DifferentiableAt ℝ e x) (heInv : DifferentiableAt ℝ e.symm (e x)) :
    inChart e x hx = (SignType.sign (fderiv ℝ e x).det : ℤ) • toOrigin x := by
  have hn (n : ℕ) (hdim : Module.finrank ℝ Z = n) :
      (integralRelativeHomologyMap n (translateZero (e x)) (translateZero_mapsTo (e x))).comp
        (integralLocalHomologyOpenPartialHomeomorphIso n e x hx).hom.hom =
          (SignType.sign (fderiv ℝ e x).det : ℤ) •
            integralRelativeHomologyMap n (translateZero x) (translateZero_mapsTo x) := by
    subst n
    exact integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign e x hx he heInv
  exact hn 3 (by simp [Z])

private theorem positive_scale_sign {d j s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : d * s = j * t)
    (hd : d ≠ 0) : SignType.sign j = SignType.sign d := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · have hj : j < 0 := by
      have hJ : j * t < 0 := by rw [← h]; exact mul_neg_of_neg_of_pos hn hs
      exact lt_of_not_ge fun hJ₀ => not_lt_of_ge (mul_nonneg hJ₀ ht.le) hJ
    rw [sign_neg hj, sign_neg hn]
  · have hj : 0 < j := by
      apply (mul_pos_iff_of_pos_right ht).mp
      rw [← h]
      exact mul_pos hp hs
    rw [sign_pos hj, sign_pos hp]

private theorem actual_normalized_sheet
    (A C : OpenPartialHomeomorph Z S) (e : OpenPartialHomeomorph S S) (p : S)
    (ha : p ∈ A.target) (hp : p ∈ e.source) (hc : e p ∈ C.target)
    (hAct : let x := A.symm p
      let coord := A.trans (e.trans C.symm)
      inChart coord x ⟨A.map_target ha, by
        change A (A.symm p) ∈ (e.trans C.symm).source
        rw [A.right_inv ha]
        exact ⟨hp, hc⟩⟩ = (SignType.sign (fderiv ℝ coord x).det : ℤ) • toOrigin x) :
    let x := A.symm p
    let coord := A.trans (e.trans C.symm)
    (inChart C.symm (e p) hc).comp
      (integralLocalHomologyOpenPartialHomeomorphIso 3 e p hp).hom.hom =
      (SignType.sign (fderiv ℝ coord x).det : ℤ) • inChart A.symm p ha := by
  intro x coord
  let k := e.trans C.symm
  let g := A.symm.trans coord
  let U := A.target ∩ k.source
  have hU : IsOpen U := A.open_target.inter k.open_source
  have hk : p ∈ k.source := ⟨hp, hc⟩
  have hmem : p ∈ U := ⟨ha, hk⟩
  have hSub (z : S) (hz : z ∈ U) : A.symm z ∈ coord.source := by
    refine ⟨A.map_target hz.1, ?_⟩
    change A (A.symm z) ∈ k.source
    rw [A.right_inv hz.1]
    exact hz.2
  have hgs : U ⊆ g.source := fun z hz => ⟨hz.1, hSub z hz⟩
  have hks : U ⊆ k.source := inter_subset_right
  have hAgree : EqOn g k U := by
    intro z hz
    change k (A (A.symm z)) = k z
    rw [A.right_inv hz.1]
  have hSame := inChart_eq_on g k p U hU hmem hgs hks hAgree
  have hg : inChart g p (hgs hmem) =
      (SignType.sign (fderiv ℝ coord x).det : ℤ) • inChart A.symm p ha := by
    unfold inChart
    rw [integralLocalHomologyOpenPartialHomeomorphIso_trans 3 A.symm coord p ha (hSub p hmem)]
    change (toOrigin (coord x)).comp
      ((integralLocalHomologyOpenPartialHomeomorphIso 3 coord x (hSub p hmem)).hom.hom.comp
        (integralLocalHomologyOpenPartialHomeomorphIso 3 A.symm p ha).hom.hom) = _
    rw [← LinearMap.comp_assoc]
    change (inChart coord x (hSub p hmem)).comp
      (integralLocalHomologyOpenPartialHomeomorphIso 3 A.symm p ha).hom.hom = _
    rw [hAct]
    apply LinearMap.ext
    intro v
    rfl
  have hTarget : inChart k p hk =
      (inChart C.symm (e p) hc).comp
        (integralLocalHomologyOpenPartialHomeomorphIso 3 e p hp).hom.hom := by
    unfold inChart
    rw [integralLocalHomologyOpenPartialHomeomorphIso_trans 3 e C.symm p hp hc]
    rfl
  exact hTarget.symm.trans (hSame.symm.trans hg)

run_cmd recordBoundary "ACTUAL_LOCAL_HOMOLOGY_TRANS_AND_DERIVATIVE_SIGN"


theorem the_original_quaternion_sphere_local_integral_map_has_its_jacobian_sign :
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
∀ chart : Bool → OpenPartialHomeomorph E3 S,
  (∀ c : Bool,
    let e := chart c;
    e.source = Set.univ ∧ e.target = {u : S | (u : E4) 0 ≠ pole c} ∧
    (∀ x : E3, (e x : E4) = A c x) ∧
    ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ e ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ, E3) ∞ e.symm e.target ∧
    (∀ x : E3,
      (Matrix.of (fun i j : Fin 4 => (Fin.cases (motive := fun _ => E4) (A c x) (d c x) j) i) :
        Matrix (Fin 4) (Fin 4) ℝ).det = (scale x)^3) ∧
    Measure.map e ((volume : Measure E3).withDensity (fun x => ENNReal.ofReal ((scale x)^3))) = σ) →
  let eq := Metric.sphere (0 : E4) 1;
  let b₄ := fun j : Fin 4 => (EuclideanSpace.single j (1 : ℝ) : E4);
  let read := fun (c : Bool) (p : S) (hp : p ∈ (chart c).target) =>
    let x := (chart c).symm p;
    let f : ContinuousMap E3 E3 := ⟨fun y => y - x, continuous_id.sub continuous_const⟩;
    let h : MapsTo f ({x}ᶜ : Set E3) ({(0 : E3)}ᶜ : Set E3) :=
      fun _ hz => sub_ne_zero.mpr hz;
    (integralRelativeHomologyMap 3 f h).comp
      (integralLocalHomologyOpenPartialHomeomorphIso 3 (chart c).symm p hp).hom.hom;
  ∀ (O : Set E4) (F : E4 → E4) (f : S → S) (e : OpenPartialHomeomorph S S),
    IsOpen O → eq ⊆ O → MapsTo F O eq → ContDiffOn ℝ ∞ F O →
    ContMDiff (𝓡 3) (𝓡 3) ∞ f → (∀ p : S, F p = (f p : E4)) →
    EqOn e f e.source →
    let D := fun x : E4 =>
      Matrix.det (Matrix.of fun (i j : Fin 4) => (fderiv ℝ F x (b₄ j)) i + F x i * x j);
    ∀ (a c : Bool) (p : S) (hp : p ∈ e.source)
      (ha : p ∈ (chart a).target) (hc : e p ∈ (chart c).target),
      D p ≠ 0 →
      let x := (chart a).symm p;
      let y := (chart c).symm (e p);
      let coord := (chart a).trans (e.trans (chart c).symm);
      D p * (scale x)^3 = (fderiv ℝ coord x).det * (scale y)^3 ∧
      (read c (e p) hc).comp
        (integralLocalHomologyOpenPartialHomeomorphIso 3 e p hp).hom.hom =
        (SignType.sign (D p) : ℤ) • read a p ha := by
  intro E3 E4 S₀ area scale pole A₀ A basis d chart hChart eq b₄ read O F f e
    hO hEq hSphere hF hf hRead hAgree D₀ a c₀ p hp ha hc hnz x y coord
  have hFrame (k : Bool) (z : Z) :
      (columns (ambient (chart k) z) (fun i => fderiv ℝ (ambient (chart k)) z (c i))).det =
        hscale z ^ 3 := by
    have hv := (hChart k).2.2.1
    have hA := funext hv
    unfold ambient
    rw [hA, hv z]
    exact (hChart k).2.2.2.2.2.1 z
  let C : PositiveChart := ⟨chart a, (hChart a).2.2.2.1, (hChart a).2.2.2.2.1, hFrame a⟩
  let T : PositiveChart := ⟨chart c₀, (hChart c₀).2.2.2.1, (hChart c₀).2.2.2.2.1, hFrame c₀⟩
  let G : Z → Z := fun z => T.e.symm (f (C.e z))
  have hxx : chart a x = p := (chart a).right_inv ha
  have hxy : coord x = y := by
    change (chart c₀).symm (e (chart a x)) = _
    rw [hxx]
  have hx : x ∈ coord.source := by
    refine ⟨(chart a).map_target ha, ?_⟩
    change chart a x ∈ (e.trans (chart c₀).symm).source
    rw [hxx]
    exact ⟨hp, hc⟩
  have hTarg : f (C.e x) ∈ T.e.target := by
    change f (chart a x) ∈ (chart c₀).target
    rw [hxx, ← hAgree hp]
    exact hc
  have hGerm : (coord : Z → Z) =ᶠ[𝓝 x] G := by
    filter_upwards [coord.open_source.mem_nhds hx] with z hz
    change (chart c₀).symm (e (chart a z)) = (chart c₀).symm (f (chart a z))
    exact congrArg (chart c₀).symm (hAgree hz.2.1)
  have hOpen : IsOpen ((f ∘ C.e) ⁻¹' T.e.target) :=
    T.e.open_target.preimage (hf.continuous.comp C.smooth.continuous)
  have hGDiff : DifferentiableAt ℝ G x :=
    ((chart_coord_smooth C T hf x hTarg).contDiffAt (hOpen.mem_nhds hTarg)).differentiableAt (by simp)
  have hCoord : DifferentiableAt ℝ coord x := hGDiff.congr_of_eventuallyEq hGerm
  have hDeriv : fderiv ℝ coord x = fderiv ℝ G x := hGerm.fderiv_eq
  have hValue : G x = y := hGerm.self_of_nhds.symm.trans hxy
  have hGeo : D₀ p * scale x ^ 3 = (fderiv ℝ coord x).det * scale y ^ 3 := by
    calc
      _ = D F (chart a x) * hscale x ^ 3 := by rw [hxx]
      _ = (fderiv ℝ G x).det * hscale (G x) ^ 3 :=
        chart_jacobian hO hEq hSphere hF hf hRead C T x hTarg
      _ = _ := by rw [hDeriv, hValue]
  have hDCoord : (fderiv ℝ coord x).det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hGeo
    exact mul_ne_zero hnz (pow_ne_zero 3 (scale_pos x).ne') hGeo
  let L := (fderiv ℝ coord x).toContinuousLinearEquivOfDetNeZero hDCoord
  have hLCoe : (L : Z →L[ℝ] Z) = fderiv ℝ coord x :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  have hFD : HasFDerivAt coord (L : Z →L[ℝ] Z) x := hLCoe.symm ▸ hCoord.hasFDerivAt
  have hFInv : DifferentiableAt ℝ coord.symm (coord x) :=
    (coord.hasFDerivAt_symm (f' := L) (coord.map_source hx)
      (by rwa [coord.left_inv hx])).differentiableAt
  refine ⟨hGeo, ?_⟩
  have hLocal := normalized_coordinate_action coord x hx hCoord hFInv
  have hMap := actual_normalized_sheet (chart a) (chart c₀) e p ha hp hc hLocal
  have hSign : SignType.sign (fderiv ℝ coord x).det = SignType.sign (D₀ p) :=
    positive_scale_sign (pow_pos (scale_pos x) 3) (pow_pos (scale_pos y) 3) hGeo hnz
  change (inChart (chart c₀).symm (e p) hc).comp
      (integralLocalHomologyOpenPartialHomeomorphIso 3 e p hp).hom.hom =
    (SignType.sign (D₀ p) : ℤ) • inChart (chart a).symm p ha
  rw [← hSign]
  exact hMap

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereLocalIntegralMapHasItsJacobianSign
