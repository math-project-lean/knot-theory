import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section

open Set Filter ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private def b653Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B653:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6e3ab70db59d_B653_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B653" then
    IO.FS.withFile "B653_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b653Boundary "BEGIN"




namespace KnotHolonomy.ProofExecution20261113.NativePhysicalSquareOnJointNormalCoefficients

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Spin := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Pair := WithLp 2 (Spin × Spin)
private abbrev dir (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private abbrev pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E4 → V) (i : Fin 4) (x : E4) : V :=
  fderiv ℝ f x (dir i)

section RealCalculus

variable {V S T : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]

private def evalB :
    (V →L[ℂ] S) →L[ℝ] V →L[ℝ] S :=
  ((ContinuousLinearMap.apply ℂ S (E := V)).flip).bilinearRestrictScalars ℝ

private theorem smooth_apply {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : Set D} {A : D → V →L[ℂ] S} {f : D → V}
    (hA : ContDiffOn ℝ ∞ A U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x => A x (f x)) U :=
  (evalB (V := V) (S := S)).isBoundedBilinearMap.contDiff.comp_contDiffOn (hA.prodMk hf)

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem smooth_comp {U : Set E4} {A : E4 → S →L[ℂ] T} {B : E4 → V →L[ℂ] S}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun x => (A x).comp (B x)) U :=
  ((ContinuousLinearMap.compL ℂ V S T).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff
    |>.comp_contDiffOn (hA.prodMk hB)

private theorem pd_apply {A : E4 → V →L[ℂ] S} {f : E4 → V} {x : E4}
    (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    pd (fun y => A y (f y)) i x = A x (pd f i x) + (pd A i x) (f x) := by
  let B : (V →L[ℂ] S) →L[ℝ] V →L[ℝ] S := evalB
  have h := (B.isBoundedBilinearMap.hasFDerivAt (A x, f x)).comp x
    (hA.hasFDerivAt.prodMk hf.hasFDerivAt)
  exact congrArg (fun D : E4 →L[ℝ] S => D (dir i)) h.fderiv

private theorem pd_clm (L : V →L[ℂ] S) {f : E4 → V} {x : E4}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    pd (fun y => L (f y)) i x = L (pd f i x) :=
  congrArg (fun D : E4 →L[ℝ] S => D (dir i))
    ((L.restrictScalars ℝ).hasFDerivAt.comp x hf.hasFDerivAt).fderiv

end RealCalculus

section OpenCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set E4} {x : E4} {f : E4 → V}

private theorem smooth_differentiable (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)

private theorem smooth_pd (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (pd f i) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2.clm_apply contDiffOn_const

private theorem pd_eq_on (hU : IsOpen U) {g : E4 → V} (heq : EqOn f g U) (hx : x ∈ U)
    (i : Fin 4) : pd f i x = pd g i x := by
  have h : f =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq hy
  exact congrArg (fun D : E4 →L[ℝ] V => D (dir i)) h.fderiv_eq

end OpenCalculus

run_cmd b653Boundary "REAL_DERIVATIVE_OF_COMPLEX_LINEAR_EVALUATION"

private abbrev CM := Spin →L[ℂ] Spin
private abbrev symbolF {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  Fin 4 → E4 → F →L[ℂ] F

private def pairFst : Pair →L[ℂ] Spin := WithLp.fstL 2 ℂ Spin Spin
private def pairSnd : Pair →L[ℂ] Spin := WithLp.sndL 2 ℂ Spin Spin

private def pairInl : Spin →L[ℂ] Pair :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Spin Spin).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ Spin Spin)

private def pairInr : Spin →L[ℂ] Pair :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Spin Spin).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ Spin Spin)

private def pairCombine (a b : CM) : Pair →L[ℂ] Pair :=
  pairInl.comp (a.comp pairSnd) + pairInr.comp (b.comp pairFst)

private theorem pairCombine_fst (a b : CM) (z : Pair) :
    pairFst (pairCombine a b z) = a (pairSnd z) := by
  change a (pairSnd z) + 0 = a (pairSnd z)
  exact add_zero _

private theorem pairCombine_snd (a b : CM) (z : Pair) :
    pairSnd (pairCombine a b z) = b (pairFst z) := by
  change 0 + b (pairFst z) = b (pairFst z)
  exact zero_add _

private theorem pairCombine_smooth {a b : E4 → CM} {U : Set E4}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun x => pairCombine (a x) (b x)) U :=
  (smooth_comp contDiffOn_const (smooth_comp ha contDiffOn_const)).add
    (smooth_comp contDiffOn_const (smooth_comp hb contDiffOn_const))

private abbrev linearAction {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (P : @symbolF F _ _) (L : E4 → F →L[ℂ] F) (f : E4 → F) (x : E4) : F :=
  (∑ i : Fin 4, P i x (pd f i x)) + L x (f x)

private abbrev literalD (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    (f : E4 → Pair) (x : E4) : Pair :=
  WithLp.toLp 2
    (linearAction (A true) (B true) (fun y => (WithLp.ofLp (f y)).2) x,
     linearAction (A false) (B false) (fun y => (WithLp.ofLp (f y)).1) x)

private theorem pair_action_eq (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    {f : E4 → Pair} {x : E4} (hf : DifferentiableAt ℝ f x) :
    literalD A B f x =
      linearAction (fun i y => pairCombine (A true i y) (A false i y))
        (fun y => pairCombine (B true y) (B false y)) f x := by
  have hp (i : Fin 4) :
      pd (fun y => (WithLp.ofLp (f y)).1) i x = pairFst (pd f i x) :=
    pd_clm pairFst hf i
  have hm (i : Fin 4) :
      pd (fun y => (WithLp.ofLp (f y)).2) i x = pairSnd (pd f i x) :=
    pd_clm pairSnd hf i
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ Spin Spin).injective
  apply Prod.ext
  · change linearAction (A true) (B true) (fun y => (WithLp.ofLp (f y)).2) x =
      pairFst ((∑ i : Fin 4, pairCombine (A true i x) (A false i x) (pd f i x)) +
        pairCombine (B true x) (B false x) (f x))
    simp only [linearAction, hm, map_add, map_sum, pairCombine_fst]
    rfl
  · change linearAction (A false) (B false) (fun y => (WithLp.ofLp (f y)).1) x =
      pairSnd ((∑ i : Fin 4, pairCombine (A true i x) (A false i x) (pd f i x)) +
        pairCombine (B true x) (B false x) (f x))
    simp only [linearAction, hp, map_add, map_sum, pairCombine_snd]
    rfl

section Normalized

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

private abbrev literalDp (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair) (f : E4 → F) (x : E4) : F :=
  G x (literalD A B (fun y => H y (f y)) x)

private def projectedPrincipal (A : Bool → Fin 4 → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair) (i : Fin 4) (x : E4) : F →L[ℂ] F :=
  (G x).comp ((pairCombine (A true i x) (A false i x)).comp (H x))

private def projectedLower (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair) (x : E4) : F →L[ℂ] F :=
  (G x).comp ((pairCombine (B true x) (B false x)).comp (H x)) +
    ∑ i : Fin 4, (G x).comp ((pairCombine (A true i x) (A false i x)).comp (pd H i x))

private theorem projected_normal
    (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    {G : E4 → Pair →L[ℂ] F} {H : E4 → F →L[ℂ] Pair}
    {U : Set E4} (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U) {f : E4 → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    EqOn (literalDp A B G H f)
      (linearAction (projectedPrincipal A G H) (projectedLower A B G H) f) U := by
  intro x hx
  have hdH := smooth_differentiable hU hH hx
  have hdf := smooth_differentiable hU hf hx
  change G x (literalD A B (fun y => H y (f y)) x) = _
  rw [pair_action_eq A B (smooth_differentiable hU (smooth_apply hH hf) hx)]
  simp only [linearAction, projectedPrincipal, projectedLower, pd_apply hdH hdf,
    map_add, map_sum, ContinuousLinearMap.comp_apply, add_apply,
    sum_apply]
  rw [Finset.sum_add_distrib]
  abel

private theorem projected_coefficients_smooth
    {A : Bool → Fin 4 → E4 → CM} {B : Bool → E4 → CM}
    {G : E4 → Pair →L[ℂ] F} {H : E4 → F →L[ℂ] Pair}
    {U : Set E4} (hU : IsOpen U) (hA : ∀ s i, ContDiffOn ℝ ∞ (A s i) U)
    (hB : ∀ s, ContDiffOn ℝ ∞ (B s) U)
    (hG : ContDiffOn ℝ ∞ G U) (hH : ContDiffOn ℝ ∞ H U) :
    (∀ i, ContDiffOn ℝ ∞ (projectedPrincipal A G H i) U) ∧
      ContDiffOn ℝ ∞ (projectedLower A B G H) U := by
  have hs (i : Fin 4) :=
    pairCombine_smooth (hA true i) (hA false i)
  exact ⟨fun i => smooth_comp hG (smooth_comp (hs i) hH),
    (smooth_comp hG (smooth_comp (pairCombine_smooth (hB true) (hB false)) hH)).add
      (ContDiffOn.sum fun i _ => smooth_comp hG (smooth_comp (hs i) (smooth_pd hU hH i)))⟩

omit [IsScalarTower ℝ ℂ F] in
private theorem linearAction_eq_on {P : @symbolF F _ _} {L : E4 → F →L[ℂ] F}
    {U : Set E4} (hU : IsOpen U) {f g : E4 → F} (h : EqOn f g U) :
    EqOn (linearAction P L f) (linearAction P L g) U := by
  intro x hx
  simp only [linearAction, pd_eq_on hU h hx, h hx]

end Normalized

run_cmd b653Boundary "ORIGINAL_PROJECTED_OPERATOR_HAS_H_DERIVATIVE_LOWER_TERM"

private abbrev Z := E4 × E4
private def sliceMap (y : E4) (x : E4) : Z := (x, y)

private theorem sliceMap_smooth (y : E4) : ContDiff ℝ ∞ (sliceMap y) :=
  contDiff_id.prodMk contDiff_const

private theorem sliceMap_fderiv (y x v : E4) :
    fderiv ℝ (sliceMap y) x v = (v, (0 : E4)) := by
  let J : E4 →L[ℝ] Z := ContinuousLinearMap.inl ℝ E4 E4
  have hFn : (fun t : E4 => J t + ((0 : E4), y)) = sliceMap y := by
    funext t
    simp [J, sliceMap]
  have hJ : HasFDerivAt (sliceMap y) J x := by
    rw [← hFn]
    exact J.hasFDerivAt.add_const ((0 : E4), y)
  exact congrArg (fun D : E4 →L[ℝ] Z => D v) hJ.fderiv

section LiteralLocality

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem literalDp_eq_on (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair)
    {U : Set E4} (hU : IsOpen U) {f g : E4 → F} (hfg : EqOn f g U) :
    EqOn (literalDp A B G H f) (literalDp A B G H g) U := by
  intro x hx
  have hfst : EqOn (fun y => (WithLp.ofLp (H y (f y))).1)
      (fun y => (WithLp.ofLp (H y (g y))).1) U :=
    fun y hy => congrArg (fun v : F => (WithLp.ofLp (H y v)).1) (hfg hy)
  have hsnd : EqOn (fun y => (WithLp.ofLp (H y (f y))).2)
      (fun y => (WithLp.ofLp (H y (g y))).2) U :=
    fun y hy => congrArg (fun v : F => (WithLp.ofLp (H y v)).2) (hfg hy)
  change G x (WithLp.toLp 2
      (linearAction (A true) (B true) (fun y => (WithLp.ofLp (H y (f y))).2) x,
       linearAction (A false) (B false) (fun y => (WithLp.ofLp (H y (f y))).1) x)) =
    G x (WithLp.toLp 2
      (linearAction (A true) (B true) (fun y => (WithLp.ofLp (H y (g y))).2) x,
       linearAction (A false) (B false) (fun y => (WithLp.ofLp (H y (g y))).1) x))
  rw [linearAction_eq_on (P := A true) (L := B true) hU hsnd hx,
      linearAction_eq_on (P := A false) (L := B false) hU hfst hx]

end LiteralLocality

run_cmd b653Boundary "LITERAL_PROJECTED_DIRAC_LOCAL_ON_ARBITRARY_FIELDS"

section JointAction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

private def jointAction (P : @symbolF F _ _) (L : E4 → F →L[ℂ] F) (g : Z → F) (w : Z) : F :=
  (∑ i : Fin 4, P i w.1 (fderiv ℝ g w (dir i, (0 : E4)))) + L w.1 (g w)

private theorem jointAction_smooth {P : @symbolF F _ _} {L : E4 → F →L[ℂ] F}
    {U : Set E4} {O : Set Z} (hO : IsOpen O) (hU : MapsTo Prod.fst O U)
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i) U) (hL : ContDiffOn ℝ ∞ L U)
    {g : Z → F} (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (jointAction P L g) O := by
  have hPD (i : Fin 4) :
      ContDiffOn ℝ ∞ (fun w : Z => fderiv ℝ g w (dir i, (0 : E4))) O :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hO).1 hg).2.clm_apply contDiffOn_const
  have hFst : ContDiffOn ℝ ∞ (fun w : Z => w.1) O := contDiff_fst.contDiffOn
  exact (ContDiffOn.sum fun i _ => smooth_apply ((hP i).comp hFst hU) (hPD i)).add
    (smooth_apply (hL.comp hFst hU) hg)

omit [IsScalarTower ℝ ℂ F] in
private theorem jointAction_add {P : @symbolF F _ _} {L : E4 → F →L[ℂ] F}
    {f g : Z → F} {w : Z} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    jointAction P L (fun z => f z + g z) w = jointAction P L f w + jointAction P L g w := by
  simp only [jointAction, fderiv_fun_add hf hg, add_apply, map_add, Finset.sum_add_distrib]
  abel

private theorem jointAction_smul {P : @symbolF F _ _} {L : E4 → F →L[ℂ] F}
    {f : Z → F} {w : Z} (hf : DifferentiableAt ℝ f w) (a : ℂ) :
    jointAction P L (fun z => a • f z) w = a • jointAction P L f w := by
  simp only [jointAction, fderiv_fun_const_smul hf a, smul_apply, map_smul, smul_add, Finset.smul_sum]

private theorem literalDp_slice
    (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair)
    {U : Set E4} {O : Set Z} (hO : IsOpen O)
    (hMaps : MapsTo Prod.fst O U) (hH : ContDiffOn ℝ ∞ H U)
    {g : Z → F} (hg : ContDiffOn ℝ ∞ g O) {w : Z} (hw : w ∈ O) :
    literalDp A B G H (fun x => g (x, w.2)) w.1 =
      jointAction (projectedPrincipal A G H) (projectedLower A B G H) g w := by
  let y := w.2
  let U' := (sliceMap y) ⁻¹' O
  have hU' : IsOpen U' := hO.preimage (sliceMap_smooth y).continuous
  have hU'U : U' ⊆ U := fun x hx => hMaps (show sliceMap y x ∈ O from hx)
  have hx : w.1 ∈ U' := hw
  have hSlice : ContDiffOn ℝ ∞ (fun x => g (x, w.2)) U' :=
    hg.comp (sliceMap_smooth y).contDiffOn (fun _ hx => hx)
  have hJointD : DifferentiableAt ℝ g w :=
    (hg.differentiableOn (by simp) w hw).differentiableAt (hO.mem_nhds hw)
  have hDerivative (i : Fin 4) :
      pd (fun x => g (x, w.2)) i w.1 = fderiv ℝ g w (dir i, (0 : E4)) := by
    have hg' : DifferentiableAt ℝ g (sliceMap y w.1) := hJointD
    have h := fderiv_comp w.1 hg' ((sliceMap_smooth y).differentiable (by simp) w.1)
    have hEval := congrArg (fun D : E4 →L[ℝ] F => D (dir i)) h
    change pd (fun x => g (x, w.2)) i w.1 =
      fderiv ℝ g w (fderiv ℝ (sliceMap y) w.1 (dir i)) at hEval
    rwa [sliceMap_fderiv] at hEval
  rw [projected_normal A B hU' (hH.mono hU'U) hSlice hx]
  simp only [linearAction, jointAction, hDerivative]

end JointAction

run_cmd b653Boundary "JOINT_SMOOTH_PHYSICAL_SLICE_AND_DERIVATIVE"

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev MatrixOperator (n : ℕ) := Coordinates n →L[ℂ] Coordinates n
private abbrev columnBasis {n : ℕ} (j : Fin n) : Coordinates n :=
  EuclideanSpace.single j (1 : ℂ)

private def coefficientMatrix {n : ℕ}
    (Q : (Z → Coordinates n) → Z → Coordinates n)
    (W : Z → MatrixOperator n) (z : Z) : MatrixOperator n :=
  ∑ j : Fin n, (PiLp.proj 2 (fun _ : Fin n => ℂ) j).smulRight
    (Q (fun w : Z => W w (columnBasis j)) z)

private theorem column_smooth {n : ℕ} {Ω : Set Z} {W : Z → MatrixOperator n}
    (hW : ContDiffOn ℝ ∞ W Ω) (v : Coordinates n) :
    ContDiffOn ℝ ∞ (fun w => W w v) Ω :=
  smooth_apply hW contDiffOn_const

private theorem coefficientMatrix_smooth {n : ℕ} {Ω : Set Z}
    (Q : (Z → Coordinates n) → Z → Coordinates n)
    (hQ : ∀ f, ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ (Q f) Ω)
    (W : Z → MatrixOperator n) (hW : ContDiffOn ℝ ∞ W Ω) :
    ContDiffOn ℝ ∞ (coefficientMatrix Q W) Ω := by
  apply ContDiffOn.sum
  intro j _
  let L : Coordinates n →L[ℝ] MatrixOperator n :=
    ((ContinuousLinearMap.smulRightL ℂ (Coordinates n) (Coordinates n))
      (PiLp.proj 2 (fun _ : Fin n => ℂ) j)).restrictScalars ℝ
  have hCol := hQ _ (column_smooth hW (columnBasis j))
  exact L.contDiff.comp_contDiffOn hCol

private theorem coefficientMatrix_eq_on {n : ℕ} {Ω : Set Z}
    (Q : (Z → Coordinates n) → Z → Coordinates n)
    (hQ : ∀ {f g}, EqOn f g Ω → EqOn (Q f) (Q g) Ω)
    {f g : Z → MatrixOperator n} (hfg : EqOn f g Ω) :
    EqOn (coefficientMatrix Q f) (coefficientMatrix Q g) Ω := by
  intro z hz
  apply Finset.sum_congr rfl
  intro j _
  have hCol : EqOn (fun w => f w (columnBasis j)) (fun w => g w (columnBasis j)) Ω :=
    fun w hw => DFunLike.congr_fun (hfg hw) (columnBasis j)
  rw [hQ hCol hz]

private theorem coefficientMatrix_eval {n : ℕ} {Ω : Set Z}
    (Q : (Z → Coordinates n) → Z → Coordinates n)
    (hLocal : ∀ {f g}, EqOn f g Ω → EqOn (Q f) (Q g) Ω)
    (hAdd : ∀ {f g}, ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ g Ω →
      ∀ z ∈ Ω, Q (fun w => f w + g w) z = Q f z + Q g z)
    (hSmul : ∀ {f}, ContDiffOn ℝ ∞ f Ω → ∀ a : ℂ, ∀ z ∈ Ω,
      Q (fun w => a • f w) z = a • Q f z)
    (W : Z → MatrixOperator n) (hW : ContDiffOn ℝ ∞ W Ω)
    (z : Z) (hz : z ∈ Ω) (v : Coordinates n) :
    coefficientMatrix Q W z v = Q (fun w => W w v) z := by
  let L : Coordinates n →ₗ[ℂ] Coordinates n :=
    { toFun := fun v => Q (fun w => W w v) z
      map_add' := by
        intro a b
        have heq : EqOn (fun w => W w (a + b)) (fun w => W w a + W w b) Ω :=
          fun w _ => (W w).map_add a b
        exact (hLocal heq hz).trans (hAdd (column_smooth hW a) (column_smooth hW b) z hz)
      map_smul' := by
        intro a b
        have heq : EqOn (fun w => W w (a • b)) (fun w => a • W w b) Ω :=
          fun w _ => (W w).map_smul a b
        exact (hLocal heq hz).trans (hSmul (column_smooth hW b) a z hz) }
  have hBasis : (∑ j : Fin n, v j • columnBasis j) = v := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr v
  calc
    _ = ∑ j : Fin n, v j • L (columnBasis j) := by
      simp only [coefficientMatrix, sum_apply, ContinuousLinearMap.smulRight_apply]
      rfl
    _ = L (∑ j : Fin n, v j • columnBasis j) := by simp only [map_sum, map_smul]
    _ = _ := congrArg L hBasis

private theorem coefficientMatrix_real_linear {n : ℕ} {Ω : Set Z}
    (Q : (Z → Coordinates n) → Z → Coordinates n)
    (hLocal : ∀ {f g}, EqOn f g Ω → EqOn (Q f) (Q g) Ω)
    (hAdd : ∀ {f g}, ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ g Ω →
      ∀ z ∈ Ω, Q (fun w => f w + g w) z = Q f z + Q g z)
    (hSmul : ∀ {f}, ContDiffOn ℝ ∞ f Ω → ∀ a : ℂ, ∀ z ∈ Ω,
      Q (fun w => a • f w) z = a • Q f z)
    {f g : Z → MatrixOperator n}
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (t s : ℝ) (z : Z) (hz : z ∈ Ω) :
    coefficientMatrix Q (fun w => t • f w + s • g w) z =
      t • coefficientMatrix Q f z + s • coefficientMatrix Q g z := by
  have ht : ContDiffOn ℝ ∞ (fun w => t • f w) Ω := hf.const_smul t
  have hs : ContDiffOn ℝ ∞ (fun w => s • g w) Ω := hg.const_smul s
  have hReal {u : Z → Coordinates n} (hu : ContDiffOn ℝ ∞ u Ω) (a : ℝ) :
      Q (fun w => a • u w) z = a • Q u z := by
    calc
      _ = Q (fun w => (algebraMap ℝ ℂ a) • u w) z := by
        apply hLocal (g := fun w => (algebraMap ℝ ℂ a) • u w) _ hz
        exact fun w _ => (algebraMap_smul ℂ a (u w)).symm
      _ = (algebraMap ℝ ℂ a) • Q u z := hSmul hu _ z hz
      _ = _ := algebraMap_smul ℂ a (Q u z)
  apply ContinuousLinearMap.ext
  intro v
  rw [add_apply, smul_apply, smul_apply,
    coefficientMatrix_eval Q hLocal hAdd hSmul f hf z hz v,
    coefficientMatrix_eval Q hLocal hAdd hSmul g hg z hz v]
  have hComb : ContDiffOn ℝ ∞ (fun w => t • f w + s • g w) Ω := ht.add hs
  rw [coefficientMatrix_eval Q hLocal hAdd hSmul _ hComb z hz v]
  change Q (fun w => t • f w v + s • g w v) z = _
  have htV : ContDiffOn ℝ ∞ (fun w => t • f w v) Ω := column_smooth ht v
  have hsV : ContDiffOn ℝ ∞ (fun w => s • g w v) Ω := column_smooth hs v
  rw [hAdd htV hsV z hz, hReal (column_smooth hf v) t, hReal (column_smooth hg v) s]

run_cmd b653Boundary "EXACT_COMPLEX_COLUMN_RECONSTRUCTION_AND_REAL_FIELD_LINEARITY"

private def physicalSquareClaim : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let Z := E × E
  let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2)
  let Pair := WithLp 2 (C × C)
  ∀ (n : ℕ), 0 < n →
  let F := EuclideanSpace ℂ (Fin n)
  let M := F →L[ℂ] F
  let basis := fun j : Fin n => EuclideanSpace.single j (1 : ℂ)
  ∀ (U : Set E), IsOpen U →
    ∀ (A : Bool → Fin 4 → E → C →L[ℂ] C) (B : Bool → E → C →L[ℂ] C),
      (∀ s i, ContDiffOn ℝ ∞ (A s i) U) →
      (∀ s, ContDiffOn ℝ ∞ (B s) U) →
    ∀ (G : E → Pair →L[ℂ] F) (H : E → F →L[ℂ] Pair),
      ContDiffOn ℝ ∞ G U → ContDiffOn ℝ ∞ H U →
      (∀ x ∈ U, ∀ q : Pair, H x (G x q) = q) →
    let Act := fun (s : Bool) (f : E → C) (x : E) =>
      (∑ i : Fin 4, A s i x (fderiv ℝ f x (e i))) + B s x (f x)
    let D := fun (f : E → Pair) (x : E) =>
      (WithLp.toLp 2
        (Act true (fun y => (WithLp.ofLp (f y)).2) x,
         Act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
    let Dp := fun (f : E → F) (x : E) => G x (D (fun y => H y (f y)) x)
    ∀ (Ω : Set Z), IsOpen Ω →
    ∀ (X : Z → E), ContDiffOn ℝ ∞ X Ω →
      Set.MapsTo X Ω U →
      let S := fun z : Z => (X z, z.2)
      let O := S '' Ω
      IsOpen O →
      ∀ (Inv : Z → Z), ContDiffOn ℝ ∞ Inv O →
        (∀ z ∈ Ω, Inv (S z) = z) →
        (∀ w ∈ O, Inv w ∈ Ω ∧ S (Inv w) = w ∧ (Inv w).2 = w.2) →
      ∃ (DN : (Z → F) → Z → F) (P : (Z → M) → Z → M),
        (∀ (f : Z → F) (z : Z),
          DN f z = Dp (fun x : E => f (Inv (x, z.2))) (X z)) ∧
        (∀ f : Z → F, ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ (DN f) Ω) ∧
        (∀ (W : Z → M) (z : Z),
          P W z = ∑ j : Fin n,
            (PiLp.proj 2 (fun _ : Fin n => ℂ) j).smulRight
              (DN (DN (fun w : Z => W w (basis j))) z)) ∧
        (∀ (W : Z → M), ContDiffOn ℝ ∞ W Ω → ContDiffOn ℝ ∞ (P W) Ω) ∧
        (∀ (W : Z → M), ContDiffOn ℝ ∞ W Ω → ∀ z ∈ Ω, ∀ v : F,
          P W z v = Dp (Dp (fun x : E => W (Inv (x, z.2)) v)) (X z) ∧
          G (X z) (H (X z) (P W z v)) = P W z v) ∧
        (∀ f g : Z → M, Set.EqOn f g Ω → Set.EqOn (P f) (P g) Ω) ∧
        ∀ (f g : Z → M), ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ g Ω →
          ∀ (t s : ℝ) z, z ∈ Ω →
            P (fun w : Z => t • f w + s • g w) z = t • P f z + s • P g z

set_option linter.unusedTactic false in
theorem physical_projected_dirac_square_pulls_back_to_smooth_normal_kernel_coefficients : physicalSquareClaim := by
  unfold physicalSquareClaim
  dsimp only
  intro n _hn U hU A B hA hB G H hG hH hHG Ω hΩ X hX hXU hO Inv hI hIL hIR
  let F := Coordinates n
  let S (z : Z) : Z := (X z, z.2)
  let O : Set Z := S '' Ω
  let Dp : (E4 → F) → E4 → F := literalDp A B G H
  let DN (f : Z → F) (z : Z) : F := Dp (fun x => f (Inv (x, z.2))) (X z)
  let Q (f : Z → F) : Z → F := DN (DN f)
  let P := coefficientMatrix Q
  let P₀ := projectedPrincipal A G H
  let L₀ := projectedLower A B G H
  let J := jointAction P₀ L₀
  have hSO : MapsTo S Ω O := fun z hz => ⟨z, hz, rfl⟩
  have hIS : MapsTo Inv O Ω := by
    rintro _ ⟨z, hz, rfl⟩
    have h : Inv (S z) = z := hIL z hz
    rw [h]
    exact hz
  have hOU : MapsTo Prod.fst O U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hXU hz
  have hS : ContDiffOn ℝ ∞ S Ω := hX.prodMk contDiff_snd.contDiffOn
  obtain ⟨hP₀, hL₀⟩ := projected_coefficients_smooth hU hA hB hG hH
  have hCom {f : Z → F} (hf : ContDiffOn ℝ ∞ f Ω) :
      ContDiffOn ℝ ∞ (f ∘ Inv) O := hf.comp hI hIS
  have hRead (f : Z → F) (hf : ContDiffOn ℝ ∞ f Ω) :
      EqOn (DN f) (fun z => J (f ∘ Inv) (S z)) Ω := by
    intro z hz
    exact literalDp_slice A B G H hO hOU hH (hCom hf) (hSO hz)
  have hDNS (f : Z → F) (hf : ContDiffOn ℝ ∞ f Ω) :
      ContDiffOn ℝ ∞ (DN f) Ω :=
    ((jointAction_smooth hO hOU hP₀ hL₀ (hCom hf)).comp hS hSO).congr (hRead f hf)
  have hOSlice (y : E4) : IsOpen (sliceMap y ⁻¹' O) :=
    hO.preimage (sliceMap_smooth y).continuous
  have hDNLocal {f g : Z → F} (heq : EqOn f g Ω) : EqOn (DN f) (DN g) Ω := by
    intro z hz
    have hSlice : EqOn (fun x => f (Inv (x, z.2))) (fun x => g (Inv (x, z.2)))
        (sliceMap z.2 ⁻¹' O) := fun x hx => heq (hIS (show (x, z.2) ∈ O from hx))
    exact literalDp_eq_on A B G H (hOSlice z.2) hSlice (show X z ∈ sliceMap z.2 ⁻¹' O from hSO hz)
  have hSquare (f : Z → F) (z : Z) (hz : z ∈ Ω) :
      Q f z = Dp (Dp (fun x => f (Inv (x, z.2)))) (X z) := by
    have hSlice : EqOn (fun x => DN f (Inv (x, z.2))) (Dp (fun x => f (Inv (x, z.2))))
        (sliceMap z.2 ⁻¹' O) := by
      intro x hx
      have h := hIR (x, z.2) (show (x, z.2) ∈ O from hx)
      have hx' : X (Inv (x, z.2)) = x := congrArg Prod.fst h.2.1
      change Dp (fun y => f (Inv (y, (Inv (x, z.2)).2))) (X (Inv (x, z.2))) = _
      rw [h.2.2, hx']
    exact literalDp_eq_on A B G H (hOSlice z.2) hSlice (show X z ∈ sliceMap z.2 ⁻¹' O from hSO hz)
  run_tac do liftM (b653Boundary "ACTUAL_JOINT_INVERSE_IDENTIFIES_ORIGINAL_PHYSICAL_DIRAC_SQUARE")
  have hAt {f : Z → F} (hf : ContDiffOn ℝ ∞ f Ω) {z : Z} (hz : z ∈ Ω) :
      DifferentiableAt ℝ (f ∘ Inv) (S z) :=
    ((hCom hf).differentiableOn (by simp) (S z) (hSO hz)).differentiableAt (hO.mem_nhds (hSO hz))
  have hDNAdd {f g : Z → F} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) :
      ∀ z ∈ Ω, DN (fun w => f w + g w) z = DN f z + DN g z := by
    intro z hz
    have hfg : ContDiffOn ℝ ∞ (fun w => f w + g w) Ω := hf.add hg
    calc
      _ = J ((fun w => f w + g w) ∘ Inv) (S z) := hRead _ hfg hz
      _ = J (f ∘ Inv) (S z) + J (g ∘ Inv) (S z) := jointAction_add (hAt hf hz) (hAt hg hz)
      _ = _ := congrArg₂ (fun a b : F => a + b) (hRead f hf hz).symm (hRead g hg hz).symm
  have hDNSmul {f : Z → F} (hf : ContDiffOn ℝ ∞ f Ω) (a : ℂ) :
      ∀ z ∈ Ω, DN (fun w => a • f w) z = a • DN f z := by
    intro z hz
    have hfa : ContDiffOn ℝ ∞ (fun w => a • f w) Ω := hf.const_smul a
    calc
      _ = J ((fun w => a • f w) ∘ Inv) (S z) := hRead _ hfa hz
      _ = a • J (f ∘ Inv) (S z) := jointAction_smul (hAt hf hz) a
      _ = _ := congrArg (fun v : F => a • v) (hRead f hf hz).symm
  have hQLocal {f g : Z → F} (heq : EqOn f g Ω) : EqOn (Q f) (Q g) Ω :=
    hDNLocal (hDNLocal heq)
  have hQS (f : Z → F) (hf : ContDiffOn ℝ ∞ f Ω) : ContDiffOn ℝ ∞ (Q f) Ω :=
    hDNS (DN f) (hDNS f hf)
  have hQAdd {f g : Z → F} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) :
      ∀ z ∈ Ω, Q (fun w => f w + g w) z = Q f z + Q g z := by
    intro z hz
    exact (hDNLocal (fun w hw => hDNAdd hf hg w hw) hz).trans (hDNAdd (hDNS _ hf) (hDNS _ hg) z hz)
  have hQSmul {f : Z → F} (hf : ContDiffOn ℝ ∞ f Ω) (a : ℂ) :
      ∀ z ∈ Ω, Q (fun w => a • f w) z = a • Q f z := by
    intro z hz
    exact (hDNLocal (fun w hw => hDNSmul hf a w hw) hz).trans (hDNSmul (hDNS _ hf) a z hz)
  have hEval (W : Z → MatrixOperator n) (hW : ContDiffOn ℝ ∞ W Ω) (z : Z) (hz : z ∈ Ω) (v : F) :
      P W z v = Q (fun w => W w v) z := coefficientMatrix_eval Q hQLocal hQAdd hQSmul W hW z hz v
  have hRange (f : Z → F) (z : Z) (hz : z ∈ Ω) :
      G (X z) (H (X z) (DN f z)) = DN f z := by
    dsimp only [DN, Dp, literalDp]
    rw [hHG (X z) (hXU hz)]
  refine ⟨DN, P, fun _ _ => rfl, hDNS, fun _ _ => rfl, coefficientMatrix_smooth Q hQS, ?_, ?_, ?_⟩
  · intro W hW z hz v
    refine ⟨(hEval W hW z hz v).trans (hSquare (fun w => W w v) z hz), ?_⟩
    rw [hEval W hW z hz v]
    exact hRange (DN (fun w => W w v)) z hz
  · intro f g hfg
    exact coefficientMatrix_eq_on Q hQLocal hfg
  · intro f g hf hg t s z hz
    exact coefficientMatrix_real_linear Q hQLocal hQAdd hQSmul hf hg t s z hz

run_cmd b653Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.NativePhysicalSquareOnJointNormalCoefficients
