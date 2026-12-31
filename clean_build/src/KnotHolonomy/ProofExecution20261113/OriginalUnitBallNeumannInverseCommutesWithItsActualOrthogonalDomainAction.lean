import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseHasActualGeneralW2pEstimate

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseCommutesWithItsActualOrthogonalDomainAction

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1100:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_477ff8c05c63_B1100_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1100" then
    IO.FS.withFile "B1100_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Metric Function
open scoped Pointwise

private abbrev X := S4StereographicMetric.E4
private abbrev B := ball (0 : X) 1
private abbrev S := ↥(sphere (0 : X) 1)
private abbrev μ : Measure X := (volume : Measure X).restrict B
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev F := Lp ℝ 2 μ
private abbrev M := Lp ℝ 2 σ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev G := WithLp 2 (F × M)
private abbrev O := X ≃ₗᵢ[ℝ] X
private abbrev V := (μ univ).toReal
private abbrev b := S4StereographicMetric.basis
private abbrev ob := EuclideanSpace.basisFun (Fin 4) ℝ
private theorem ob_eq (i : Fin 4) : ob i = b i := EuclideanSpace.basisFun_apply _ _ i

private theorem basis_expansion (x : X) : (∑ i : Fin 4, inner ℝ (b i) x • b i) = x := by
  simpa only [ob_eq] using ob.sum_repr' x
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ f x (b i)

set_option maxHeartbeats 2500000 in
private def bulk (R : O) : X ≃ᵐ X where
  toFun := R
  invFun := R.symm
  left_inv := R.symm_apply_apply
  right_inv := R.apply_symm_apply
  measurable_toFun := R.continuous.measurable
  measurable_invFun := R.symm.continuous.measurable

run_cmd recordBoundary "LITERAL_AMBIENT_ORTHOGONAL_MEASURABLE_EQUIV"
private theorem bulk_apply (R : O) (x : X) : bulk R x = R x := rfl
set_option maxHeartbeats 1200000 in
private theorem bulk_ball (R : O) : (fun x : X => R x) ⁻¹' B = B := by
  apply Set.ext
  intro x
  change dist (R x) 0 < 1 ↔ dist x 0 < 1
  exact Iff.of_eq (congrArg (· < (1 : ℝ))
    ((dist_zero_right (R x)).trans ((R.norm_map x).trans (dist_zero_right x).symm)))

run_cmd recordBoundary "LITERAL_OPEN_UNIT_BALL_INVARIANT"

set_option maxHeartbeats 1200000 in
private theorem bulk_volume (R : O) :
    MeasurePreserving (fun x : X => R x) (volume : Measure X) volume := R.measurePreserving

run_cmd recordBoundary "LITERAL_ORTHOGONAL_HAAR_INVARIANT"

set_option maxHeartbeats 1200000 in
private theorem bulk_preserving (R : O) : MeasurePreserving (bulk R) μ μ := by
  have hSub := (bulk_volume R).restrict_preimage (s := B) measurableSet_ball
  rw [bulk_ball R] at hSub
  exact hSub

private def boundaryFun (R : O) (θ : S) : S :=
  ⟨R θ, by
    change dist (R (θ : X)) 0 = 1
    have h : dist (θ : X) 0 = 1 := θ.property
    simpa only [dist_zero_right,R.norm_map] using h⟩

private theorem boundary_value (R : O) (θ : S) : (boundaryFun R θ : X) = R θ := rfl

private def boundary (R : O) : S ≃ᵐ S where
  toFun := boundaryFun R
  invFun := boundaryFun R.symm
  left_inv := fun θ => Subtype.ext (R.symm_apply_apply (θ : X))
  right_inv := fun θ => Subtype.ext (R.apply_symm_apply (θ : X))
  measurable_toFun := (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (R.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

private abbrev cone (Q : Set S) : Set X :=
  Ioo (0 : ℝ) 1 • ((fun θ : S => (θ : X)) '' Q)

run_cmd recordBoundary "BEGIN_preimage_cone"
set_option maxHeartbeats 2500000 in
private theorem preimage_cone (R : O) (Q : Set S) :
    bulk R ⁻¹' cone Q = cone (boundary R ⁻¹' Q) := by
  ext x
  constructor
  · intro hx
    change R x ∈ cone Q at hx
    rcases hx with ⟨t,ht,_,⟨θ,hθ,rfl⟩,hEq⟩
    refine ⟨t,ht,(boundary R).symm θ,⟨(boundary R).symm θ,?_,rfl⟩,?_⟩
    · change boundary R ((boundary R).symm θ) ∈ Q
      rw [MeasurableEquiv.apply_symm_apply]
      exact hθ
    · apply R.injective
      change R (t • R.symm (θ : X)) = R x
      rwa [map_smul,R.apply_symm_apply]
  · intro hx
    rcases hx with ⟨t,ht,_,⟨θ,hθ,rfl⟩,rfl⟩
    refine ⟨t,ht,boundary R θ,⟨boundary R θ,hθ,rfl⟩,?_⟩
    exact (R.map_smul t (θ : X)).symm

run_cmd recordBoundary "BEGIN_boundary_preserving"
set_option maxHeartbeats 2500000 in
private theorem boundary_preserving (R : O) : MeasurePreserving (boundary R) σ σ := by
  refine ⟨(boundary R).measurable,?_⟩
  apply Measure.ext
  intro Q hQ
  rw [Measure.map_apply (boundary R).measurable hQ]
  change (volume : Measure X).toSphere (boundary R ⁻¹' Q) = (volume : Measure X).toSphere Q
  rw [Measure.toSphere_apply' _ ((boundary R).measurable hQ),Measure.toSphere_apply' _ hQ]
  change (Module.finrank ℝ X : ℝ≥0∞) * volume (cone (boundary R ⁻¹' Q)) =
    (Module.finrank ℝ X : ℝ≥0∞) * volume (cone Q)
  rw [← preimage_cone]
  exact congrArg ((Module.finrank ℝ X : ℝ≥0∞) * ·)
    ((show MeasurePreserving (bulk R) (volume : Measure X) volume from R.measurePreserving).measure_preimage_equiv (cone Q))

run_cmd recordBoundary "BEGIN_lp_inverse"
set_option maxHeartbeats 2500000 in
private theorem lp_inverse {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (e : α ≃ᵐ α) (h : MeasurePreserving e ν ν) (u : Lp ℝ 2 ν) :
    Lp.compMeasurePreserving e.symm h.symm (Lp.compMeasurePreserving e h u) = u := by
  apply Lp.ext
  apply (Lp.coeFn_compMeasurePreserving _ h.symm).trans
  exact (h.symm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u h)).trans
    (Eventually.of_forall fun x => congrArg (fun y => u y) (e.apply_symm_apply x))

run_cmd recordBoundary "BEGIN_pullLp"
set_option maxHeartbeats 2500000 in
private def pullLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (e : α ≃ᵐ α) (h : MeasurePreserving e ν ν) : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 ν where
  toLinearEquiv :=
    { Lp.compMeasurePreservingₗ ℝ e h with
      invFun := Lp.compMeasurePreserving e.symm h.symm
      left_inv := lp_inverse e h
      right_inv := lp_inverse e.symm h.symm }
  norm_map' := fun u => Lp.norm_compMeasurePreserving u h

private theorem pullLp_read {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (e : α ≃ᵐ α) (h : MeasurePreserving e ν ν) (u : Lp ℝ 2 ν) :
    (fun x => pullLp e h u x) =ᵐ[ν] fun x => u (e x) := Lp.coeFn_compMeasurePreserving u h

private theorem pullLp_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (e : α ≃ᵐ α) (h : MeasurePreserving e ν ν) (u : Lp ℝ 2 ν) :
    (∫ x, pullLp e h u x ∂ν) = ∫ x, u x ∂ν :=
  (integral_congr_ae (pullLp_read e h u)).trans (h.integral_comp' u)

private abbrev pullF (R : O) := pullLp (bulk R) (bulk_preserving R)
private abbrev pullM (R : O) := pullLp (boundary R) (boundary_preserving R)

run_cmd recordBoundary "BEGIN_pullF_inverse"
set_option maxHeartbeats 2500000 in
private theorem pullF_inverse (R : O) (u : F) : pullF R.symm (pullF R u) = u := by
  apply Lp.ext
  apply (pullLp_read (bulk R.symm) (bulk_preserving R.symm) (pullF R u)).trans
  exact ((bulk_preserving R.symm).quasiMeasurePreserving.ae_eq_comp
    (pullLp_read (bulk R) (bulk_preserving R) u)).trans
    (Eventually.of_forall fun x => congrArg (fun y => u y) (R.apply_symm_apply x))

run_cmd recordBoundary "ACTUAL_HAAR_BALL_AND_RADIAL_CONE_SPHERE_MEASURE_PRESERVING_PULLBACKS"


private def slope (u : A) : X →ₗ[ℝ] F :=
  ∑ j : Fin 4, (innerSL ℝ (b j)).toLinearMap.smulRight (u j.succ)

private theorem slope_apply (u : A) (x : X) :
    slope u x = ∑ j : Fin 4, inner ℝ (b j) x • u j.succ := by
  simp only [slope,LinearMap.sum_apply,LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe,innerSL_apply_apply]

private theorem slope_basis (u : A) (i : Fin 4) : slope u (b i) = u i.succ := by
  rw [slope_apply]
  have he (j : Fin 4) : inner ℝ (b j) (b i) = if j = i then 1 else 0 := by
    rw [← ob_eq j,← ob_eq i,ob.inner_eq_ite]
  simp_rw [he]
  simp

private def actionA (R : O) : A →ₗ[ℝ] A where
  toFun u := WithLp.toLp 2 (Fin.cases (pullF R (u 0)) (fun i => pullF R (slope u (R (b i)))))
  map_add' u v := by
    apply PiLp.ext
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · change pullF R (u 0+v 0) = pullF R (u 0)+pullF R (v 0)
      exact map_add _ _ _
    · change pullF R (slope (u+v) (R (b i))) = pullF R (slope u (R (b i)))+pullF R (slope v (R (b i)))
      simp only [slope_apply,PiLp.add_apply,smul_add,Finset.sum_add_distrib,map_add]
  map_smul' r u := by
    apply PiLp.ext
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · change pullF R (r • u 0) = r • pullF R (u 0)
      exact map_smul _ _ _
    · change pullF R (slope (r • u) (R (b i))) = r • pullF R (slope u (R (b i)))
      rw [← map_smul]
      congr 1
      simp only [slope_apply,PiLp.smul_apply,Finset.smul_sum,smul_smul,mul_comm r]

private theorem action_zero (R : O) (u : A) : actionA R u 0 = pullF R (u 0) := rfl

private theorem action_succ (R : O) (u : A) (i : Fin 4) :
    actionA R u i.succ = ∑ j : Fin 4, inner ℝ (b j) (R (b i)) • pullF R (u j.succ) := by
  change pullF R (slope u (R (b i))) = _
  rw [slope_apply,map_sum]
  simp only [map_smul]

private theorem slope_action (R : O) (u : A) (x : X) :
    slope (actionA R u) x = pullF R (slope u (R x)) := by
  have he : slope (actionA R u) =
      (pullF R).toLinearEquiv.toLinearMap.comp ((slope u).comp R.toLinearEquiv.toLinearMap) := by
    apply ob.toBasis.ext
    intro i
    change slope (actionA R u) (ob i) = pullF R (slope u (R (ob i)))
    rw [ob_eq,slope_basis]
    rfl
  exact congrArg (fun L : X →ₗ[ℝ] F => L x) he

private theorem action_inverse (R : O) (u : A) : actionA R.symm (actionA R u) = u := by
  apply PiLp.ext
  intro k
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [action_zero,action_zero,pullF_inverse]
  · change pullF R.symm (slope (actionA R u) (R.symm (b i))) = _
    rw [slope_action,R.apply_symm_apply,pullF_inverse,slope_basis]

private abbrev coeff (R : O) (j i : Fin 4) : ℝ := inner ℝ (b j) (R (b i))

private theorem coeff_ortho (R : O) (j k : Fin 4) :
    (∑ i : Fin 4, coeff R j i * coeff R k i) = if j = k then 1 else 0 := by
  classical
  calc
    _ = ∑ i : Fin 4, inner ℝ (b j) ((ob.map R) i) * inner ℝ ((ob.map R) i) (b k) := by
      apply Finset.sum_congr rfl
      intro i _
      have he : (ob.map R) i = R (b i) := congrArg (fun x : X => R x) (ob_eq i)
      rw [he]
      exact congrArg (fun t => coeff R j i * t) (real_inner_comm (R (b i)) (b k))
    _ = inner ℝ (b j) (b k) := (ob.map R).sum_inner_mul_inner _ _
    _ = _ := by rw [← ob_eq j,← ob_eq k,ob.inner_eq_ite]

private theorem summed_inner (R : O) (u v : A) :
    (∑ i : Fin 4, inner ℝ (actionA R u i.succ) (actionA R v i.succ)) =
      ∑ i : Fin 4, inner ℝ (u i.succ) (v i.succ) := by
  classical
  let h (j k : Fin 4) := inner ℝ (u j.succ) (v k.succ)
  have hi (i : Fin 4) : inner ℝ (actionA R u i.succ) (actionA R v i.succ) =
      ∑ j : Fin 4, ∑ k : Fin 4, (coeff R j i * coeff R k i) * h j k := by
    rw [action_succ,action_succ,sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [real_inner_smul_left,real_inner_smul_right,(pullF R).inner_map_map,h]
    ring
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (coeff R j i * coeff R k i) * h j k :=
      Finset.sum_congr rfl (fun i _ => hi i)
    _ = ∑ j : Fin 4, ∑ k : Fin 4, ∑ i : Fin 4, (coeff R j i * coeff R k i) * h j k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ j : Fin 4, ∑ k : Fin 4, (if j = k then 1 else 0) * h j k := by
      simp_rw [← Finset.sum_mul,coeff_ortho]
    _ = _ := by simp [h]

private theorem action_norm (R : O) (u : A) : ‖actionA R u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have h (a : A) : inner ℝ a a = inner ℝ (a 0) (a 0) +
      ∑ i : Fin 4, inner ℝ (a i.succ) (a i.succ) := by
    rw [PiLp.inner_apply]
    exact Fin.sum_univ_succ (fun i => inner ℝ (a i) (a i))
  rw [← real_inner_self_eq_norm_sq (actionA R u),← real_inner_self_eq_norm_sq u,
    h (actionA R u),h u,action_zero,(pullF R).inner_map_map,summed_inner]

private def ambient (R : O) : A ≃ₗᵢ[ℝ] A where
  toLinearEquiv :=
    { actionA R with
      invFun := actionA R.symm
      left_inv := action_inverse R
      right_inv := by
        intro u
        change actionA R (actionA R.symm u) = u
        simpa only [LinearIsometryEquiv.symm_symm] using action_inverse R.symm u }
  norm_map' := action_norm R

private theorem ambient_apply (R : O) (u : A) : ambient R u = actionA R u := rfl
private theorem ambient_symm (R : O) (u : A) : (ambient R).symm u = actionA R.symm u := rfl

run_cmd recordBoundary "ACTUAL_FIVE_SLOT_HILBERT_ISOMETRY_WITH_THE_LITERAL_GRADIENT_MATRIX"


private abbrev smooth (a : A) : Prop :=
  ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ ((a 0 : F) : X → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : X → ℝ) =ᵐ[μ] d f i

private theorem chain (R : O) {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (x : X) :
    d (f ∘ R) i x = ∑ j : Fin 4, coeff R j i * d f j (R x) := by
  let L : X →L[ℝ] X := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hf' := (hf.differentiable (by simp)).differentiableAt.hasFDerivAt (x := R x)
  have h := hf'.comp x L.hasFDerivAt
  change (fderiv ℝ (f ∘ R) x) (b i) = _
  rw [h.fderiv]
  change (fderiv ℝ f (R x)) (R (b i)) = _
  calc
    _ = (fderiv ℝ f (R x)) (∑ j : Fin 4, coeff R j i • b j) :=
      congrArg (fderiv ℝ f (R x)) (basis_expansion (R (b i))).symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,d]

private theorem read_pull {a : F} {f : X → ℝ} (R : O) (h : (a : X → ℝ) =ᵐ[μ] f) :
    (pullF R a : X → ℝ) =ᵐ[μ] f ∘ R :=
  (pullLp_read (bulk R) (bulk_preserving R) a).trans
    ((bulk_preserving R).quasiMeasurePreserving.ae_eq_comp h)

private theorem read_smooth (R : O) {a : A} {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ((a 0 : F) : X → ℝ) =ᵐ[μ] f)
    (hD : ∀ i : Fin 4, ((a i.succ : F) : X → ℝ) =ᵐ[μ] d f i) :
    ContDiff ℝ ∞ (f ∘ R) ∧ (((actionA R a) 0 : F) : X → ℝ) =ᵐ[μ] f ∘ R ∧
    ∀ i : Fin 4, (((actionA R a) i.succ : F) : X → ℝ) =ᵐ[μ] d (f ∘ R) i := by
  refine ⟨hf.comp R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff, ?_, ?_⟩
  · rw [action_zero]
    exact read_pull R h0
  · intro i
    rw [action_succ]
    have hTerm (j : Fin 4) :
        ((coeff R j i • pullF R (a j.succ) : F) : X → ℝ) =ᵐ[μ]
          fun x => coeff R j i * d f j (R x) := by
      filter_upwards [Lp.coeFn_smul (coeff R j i) (pullF R (a j.succ)),read_pull R (hD j)] with x hx hj
      exact hx.trans (congrArg (coeff R j i * ·) hj)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 4 => coeff R j i • pullF R (a j.succ)),
      ae_all_iff.2 hTerm] with x hx hj
    exact hx.trans ((Finset.sum_congr rfl (fun j _ => hj j)).trans (chain R hf i x).symm)

private theorem action_graph (R : O) {H : Submodule ℝ A} (hH : (H : Set A) = closure {a | smooth a}) :
    MapsTo (actionA R) (H : Set A) (H : Set A) := by
  have hs : MapsTo (actionA R) {a | smooth a} {a | smooth a} := by
    intro a ha
    obtain ⟨f,hf,h0,hD⟩ := ha
    exact ⟨f ∘ R,read_smooth R hf h0 hD⟩
  rw [hH]
  exact hs.closure (ambient R).continuous

private def restrictEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] E) (Q : Submodule ℝ E)
    (hF : MapsTo e (Q : Set E) (Q : Set E)) (hB : MapsTo e.symm (Q : Set E) (Q : Set E)) :
    Q ≃ₗᵢ[ℝ] Q where
  toLinearEquiv :=
    { toFun := fun u => ⟨e u.val,hF u.property⟩
      invFun := fun u => ⟨e.symm u.val,hB u.property⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply u.val)
      right_inv := fun u => Subtype.ext (e.apply_symm_apply u.val)
      map_add' := fun u v => Subtype.ext (e.map_add u.val v.val)
      map_smul' := fun r u => Subtype.ext (e.map_smul r u.val) }
  norm_map' := fun u => e.norm_map u.val

private def graphPull (R : O) {H : Submodule ℝ A} (hH : (H : Set A) = closure {a | smooth a}) :
    H ≃ₗᵢ[ℝ] H :=
  restrictEquiv (ambient R) H (action_graph R hH) (action_graph R.symm hH)

private theorem graph_val (R : O) {H : Submodule ℝ A} (hH : (H : Set A) = closure {a | smooth a})
    (u : H) : (graphPull R hH u).val = actionA R u.val := rfl

private abbrev TraceRead {H : Submodule ℝ A} (trace : H →L[ℝ] M) : Prop :=
  ∀ (v : H) (f : X → ℝ), ContDiff ℝ ∞ f → ((v.val 0 : F) : X → ℝ) =ᵐ[μ] f →
    (∀ i : Fin 4, ((v.val i.succ : F) : X → ℝ) =ᵐ[μ] d f i) →
    ((trace v : M) : S → ℝ) =ᵐ[σ] fun θ : S => f (θ : X)

private theorem trace_pull (R : O) {H : Submodule ℝ A} (hH : (H : Set A) = closure {a | smooth a})
    (hCl : IsClosed (H : Set A)) (trace : H →L[ℝ] M) (hRead : TraceRead trace) (u : H) :
    trace (graphPull R hH u) = pullM R (trace u) := by
  let Good : Set H := {v | trace (graphPull R hH v) = pullM R (trace v)}
  have hGood : IsClosed Good := isClosed_eq (trace.continuous.comp (graphPull R hH).continuous)
    ((pullM R).continuous.comp trace.continuous)
  have hImage : IsClosed (Subtype.val '' Good : Set A) := hCl.isClosedMap_subtype_val _ hGood
  have hSubset : {a | smooth a} ⊆ Subtype.val '' Good := by
    intro a ha
    let v : H := ⟨a,by
      change a ∈ (H : Set A)
      rw [hH]
      exact subset_closure ha⟩
    refine ⟨v,?_,rfl⟩
    obtain ⟨f,hf,h0,hD⟩ := ha
    obtain ⟨hg,hg0,hgD⟩ := read_smooth R hf h0 hD
    have h1 := hRead (graphPull R hH v) (f ∘ R) hg hg0 hgD
    have h2 := (pullLp_read (boundary R) (boundary_preserving R) (trace v)).trans
      ((boundary_preserving R).quasiMeasurePreserving.ae_eq_comp (hRead v f hf h0 hD))
    exact Lp.ext (h1.trans h2.symm)
  have hu : u.val ∈ closure {a | smooth a} := hH ▸ u.property
  obtain ⟨v,hv,hEq⟩ := closure_minimal hSubset hImage hu
  have : v = u := Subtype.ext hEq
  exact this ▸ hv

private abbrev AvgRead {H : Submodule ℝ A} (avg : H →L[ℝ] ℝ) : Prop :=
  ∀ u : H, avg u = (∫ x : X, (u.val 0 : F) x ∂μ) / V

private theorem avg_pull (R : O) {H : Submodule ℝ A} (hH : (H : Set A) = closure {a | smooth a})
    (avg : H →L[ℝ] ℝ) (hRead : AvgRead avg) (u : H) :
    avg (graphPull R hH u) = avg u := by
  rw [hRead,hRead,graph_val,action_zero,pullLp_integral]

private theorem constant_pull (R : O) {H : Submodule ℝ A} (hH : (H : Set A) = closure {a | smooth a})
    (hFaithful : ∀ u v : H, (u.val 0 : F) = v.val 0 → u = v)
    (constant : ℝ →L[ℝ] H) (hConst : ∀ t : ℝ, (((constant t).val 0 : F) : X → ℝ) =ᵐ[μ] fun _ => t) (q : ℝ) :
    graphPull R hH (constant q) = constant q := by
  apply hFaithful
  rw [graph_val,action_zero]
  exact Lp.ext ((read_pull R (hConst q)).trans (hConst q).symm)

run_cmd recordBoundary "THE_EXACT_H1_GRAPH_TRACE_AVERAGE_AND_CONSTANTS_ARE_TRANSPORTED"


private def dataAmbient (R : O) : G ≃ₗᵢ[ℝ] G where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (F × M)).trans
    (((pullF R).toLinearEquiv.prodCongr (pullM R).toLinearEquiv).trans
      (WithLp.linearEquiv 2 ℝ (F × M)).symm)
  norm_map' := by
    intro q
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    change ‖pullF R (WithLp.ofLp q).1‖ ^ 2 + ‖pullM R (WithLp.ofLp q).2‖ ^ 2 =
      ‖(WithLp.ofLp q).1‖ ^ 2 + ‖(WithLp.ofLp q).2‖ ^ 2
    rw [(pullF R).norm_map,(pullM R).norm_map]

private theorem data_first (R : O) (q : G) :
    (WithLp.ofLp (dataAmbient R q)).1 = pullF R (WithLp.ofLp q).1 := rfl

private theorem data_second (R : O) (q : G) :
    (WithLp.ofLp (dataAmbient R q)).2 = pullM R (WithLp.ofLp q).2 := rfl

private abbrev compatible : Set G :=
  {q | (∫ x : X, ((WithLp.ofLp q).1 : F) x ∂μ) = ∫ z : S, ((WithLp.ofLp q).2 : M) z ∂σ}

private theorem data_mem (R : O) {P : Submodule ℝ G} (hP : (P : Set G) = compatible) (q : G) :
    dataAmbient R q ∈ P ↔ q ∈ P := by
  change dataAmbient R q ∈ (P : Set G) ↔ q ∈ (P : Set G)
  rw [hP]
  change (∫ x : X, ((WithLp.ofLp (dataAmbient R q)).1 : F) x ∂μ) =
      (∫ z : S, ((WithLp.ofLp (dataAmbient R q)).2 : M) z ∂σ) ↔
    (∫ x : X, ((WithLp.ofLp q).1 : F) x ∂μ) = (∫ z : S, ((WithLp.ofLp q).2 : M) z ∂σ)
  rw [data_first,data_second,pullLp_integral,pullLp_integral]

private def dataPull (R : O) {P : Submodule ℝ G} (hP : (P : Set G) = compatible) : P ≃ₗᵢ[ℝ] P :=
  restrictEquiv (dataAmbient R) P
    (fun q hq => (data_mem R hP q).2 hq)
    (fun q hq => by
      apply (data_mem R hP ((dataAmbient R).symm q)).1
      rw [(dataAmbient R).apply_symm_apply]
      exact hq)

private theorem pullData_val (R : O) {P : Submodule ℝ G} (hP : (P : Set G) = compatible) (q : P) :
    (dataPull R hP q).val = dataAmbient R q.val := rfl

private abbrev test {H : Submodule ℝ A} (trace : H →L[ℝ] M) (q : G) (u v : H) : Prop :=
  (∑ i : Fin 4, ∫ x : X, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
    (∫ z : S, ((WithLp.ofLp q).2 : M) z * (trace v : M) z ∂σ) -
    (∫ x : X, ((WithLp.ofLp q).1 : F) x * (v.val 0 : F) x ∂μ)

private theorem pair_eq_inner {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u v : Lp ℝ 2 ν) : (∫ x, u x * v x ∂ν) = inner ℝ u v := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply',conj_trivial]

private theorem test_pull (R : O) {H : Submodule ℝ A} (hH : (H : Set A) = closure {a | smooth a})
    (hCl : IsClosed (H : Set A)) (trace : H →L[ℝ] M) (hTraceRead : TraceRead trace)
    {P : Submodule ℝ G} (hP : (P : Set G) = compatible) (q : P) (u v : H) :
    test trace (dataPull R hP q).val (graphPull R hH u) (graphPull R hH v) ↔ test trace q.val u v := by
  unfold test
  simp_rw [pair_eq_inner,pullData_val,graph_val,data_first,data_second,trace_pull R hH hCl trace hTraceRead,
    action_zero,(pullF R).inner_map_map,(pullM R).inner_map_map,summed_inner]

private theorem inverse_pull (R : O) {H : Submodule ℝ A} (hH : (H : Set A) = closure {a | smooth a})
    (hCl : IsClosed (H : Set A)) (trace : H →L[ℝ] M) (hTraceRead : TraceRead trace)
    (avg : H →L[ℝ] ℝ) (hAvg : AvgRead avg)
    {P : Submodule ℝ G} (hP : (P : Set G) = compatible)
    (inv : P →L[ℝ] LinearMap.ker avg.toLinearMap)
    (hSolve : ∀ q : P,
      avg (inv q).val = 0 ∧ (∀ v : H, test trace q.val (inv q).val v) ∧
        ∀ w : H, avg w = 0 → (∀ v : H, test trace q.val w v) → w = (inv q).val)
    (q : P) : (inv (dataPull R hP q)).val = graphPull R hH (inv q).val := by
  symm
  apply (hSolve (dataPull R hP q)).2.2
  · rw [avg_pull R hH avg hAvg]
    exact (hSolve q).1
  · intro v
    have h := (test_pull R hH hCl trace hTraceRead hP q (inv q).val ((graphPull R hH).symm v)).2
      ((hSolve q).2.1 ((graphPull R hH).symm v))
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h

run_cmd recordBoundary "THE_SAME_COMPATIBLE_DATA_AND_SIGNED_GREEN_TESTS_GIVE_INVERSE_COVARIANCE"


set_option linter.unusedTactic false in
theorem same_original_unit_ball_Neumann_inverse_commutes_with_the_actual_orthogonal_pullback :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        (∀ p : ℝ, 2 < p →
          let ep := ENNReal.ofReal p;
          let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
          let surf := fun h : E4 → ℝ =>
            (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
            ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
              (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            (∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              surf hSmooth < ⊤ →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p))) ∧
            let BN := fun h : S → ℝ =>
              (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            let Jp := Lp ℝ ep μ;
            ∀ (data : P) (h : S → ℝ),
              let f : E4 → ℝ := (WithLp.ofLp data.val).1;
              MemLp f ep μ → Measurable h → BN h < ⊤ →
              (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
              let u : H := (inverse data).val;
              ∃ (U₀ : Jp) (U₁ : Fin 4 → Jp) (U₂ : Fin 4 → Fin 4 → Jp),
                (fun x : E4 => U₀ x) =ᵐ[μ] ((u.val 0 : F) : E4 → ℝ) ∧
                (∀ i : Fin 4, (fun x : E4 => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : E4 → ℝ)) ∧
                (∀ i j : Fin 4, ∀ ψ : E4 → ℝ,
                  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, U₂ i j x * ψ x ∂μ) = -(∫ x : E4, U₁ i x * d ψ j x ∂μ)) ∧
                (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                N (fun x : E4 => U₀ x) + (∑ i : Fin 4, N (fun x : E4 => U₁ i x)) +
                  (∑ i : Fin 4, ∑ j : Fin 4, N (fun x : E4 => U₂ i j x)) ≤
                    Aₚ * (N f + (BN h).toReal ^ (1 / p))) ∧
        ∀ R : E4 ≃ₗᵢ[ℝ] E4,
          let rS := fun θ : S => (⟨R (θ : E4), by
            have h := θ.property
            change dist (R (θ : E4)) 0 = 1
            have hn : ‖(θ : E4)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using h
            simpa [dist_zero_right] using hn
          ⟩ : S);
          MeasurePreserving (fun x : E4 => R x) μ μ ∧ MeasurePreserving rS σ σ ∧
          ∃ (pullF : F ≃ₗᵢ[ℝ] F) (pullM : M ≃ₗᵢ[ℝ] M) (pullH : H ≃ₗᵢ[ℝ] H)
              (pullData : P ≃ₗᵢ[ℝ] P),
            (∀ f : F, (fun x : E4 => pullF f x) =ᵐ[μ] fun x => f (R x)) ∧
            (∀ h : M, (fun θ : S => pullM h θ) =ᵐ[σ] fun θ => h (rS θ)) ∧
            (∀ u : H, (pullH u).val 0 = pullF (u.val 0) ∧
              (∀ i : Fin 4, (pullH u).val i.succ =
                ∑ j : Fin 4, (inner ℝ (b j) (R (b i))) • pullF (u.val j.succ)) ∧
              trace (pullH u) = pullM (trace u) ∧ avg (pullH u) = avg u) ∧
            (∀ q : ℝ, pullH (constant q) = constant q) ∧
            (∀ d : P, (WithLp.ofLp (pullData d).val).1 = pullF (WithLp.ofLp d.val).1 ∧
              (WithLp.ofLp (pullData d).val).2 = pullM (WithLp.ofLp d.val).2) ∧
            (∀ (d : P) (u v : H), test (pullData d).val (pullH u) (pullH v) ↔ test d.val u v) ∧
            ∀ d : P, (inverse (pullData d)).val = pullH ((inverse d).val) := by
  intro E4 B S μ σ F M A G V b d Smooth Weak C dc lapC normalC normal lap
  obtain ⟨hVol,H,avg,constant,trace,hWeak,hSmooth,hClosed,hFaithful,hAvg,hConst,hTrace,
    hCoercive,hTraceRead,P,hCompatible,hPClosed,inverse,hWeakSolve,hSmoothSolve,hEstimate⟩ :=
    OriginalUnitBallNeumannInverseHasActualGeneralW2pEstimate.the_same_mean_zero_inverse_has_the_general_actual_W2p_and_Besov_estimate
  refine ⟨hVol,H,avg,constant,trace,hWeak,hSmooth,hClosed,hFaithful,hAvg,hConst,hTrace,
    hCoercive,hTraceRead,P,hCompatible,hPClosed,inverse,hWeakSolve,hSmoothSolve,hEstimate,?_⟩
  intro R rS
  refine ⟨bulk_preserving R,boundary_preserving R,pullF R,pullM R,graphPull R hSmooth,dataPull R hCompatible,
    pullLp_read (bulk R) (bulk_preserving R),pullLp_read (boundary R) (boundary_preserving R),?_,?_,?_,?_,?_⟩
  · intro u
    exact ⟨action_zero R u.val,action_succ R u.val,trace_pull R hSmooth hClosed trace hTraceRead u,
      avg_pull R hSmooth avg hAvg u⟩
  · exact constant_pull R hSmooth hFaithful constant (fun q => (hConst q).2.1)
  · intro q
    exact ⟨data_first R q.val,data_second R q.val⟩
  · exact test_pull R hSmooth hClosed trace hTraceRead hCompatible
  · have hSolve (q : P) : avg (inverse q).val = 0 ∧
        (∀ v : H, test trace q.val (inverse q).val v) ∧
        ∀ w : H, avg w = 0 → (∀ v : H, test trace q.val w v) → w = (inverse q).val :=
      ⟨(hWeakSolve q).1,(hWeakSolve q).2.2.1,(hWeakSolve q).2.2.2⟩
    exact inverse_pull R hSmooth hClosed trace hTraceRead avg hAvg hCompatible inverse hSolve


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseCommutesWithItsActualOrthogonalDomainAction
