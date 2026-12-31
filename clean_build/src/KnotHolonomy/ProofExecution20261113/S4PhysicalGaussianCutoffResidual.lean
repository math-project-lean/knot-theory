import KnotHolonomy.ProofExecution20261113.S4NativeNormalToProjectedDiracPhase
import KnotHolonomy.ProofExecution20261113.NativePhysicalSquareOnJointNormalCoefficients
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Filter ContinuousLinearMap KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff Topology BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedTactic false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianCutoffResidual

private def mark (stage : String) : IO Unit := do
  let message := s!"B660:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5670c7c86db3_B660_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B660" then
    IO.FS.withFile "B660_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd mark "BEGIN"

private abbrev Spin := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Pair := WithLp 2 (Spin × Spin)
private abbrev dir (i : Fin 4) : E4 := S4StereographicMetric.basis i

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
private theorem smooth_comp {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : Set D} {A : D → S →L[ℂ] T} {B : D → V →L[ℂ] S}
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


section CutoffCalculus

variable {F S : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]

private theorem real_map_smul (L : F →L[ℂ] S) (a : ℝ) (v : F) :
    L (a • v) = a • L v :=
  (L.restrictScalars ℝ).map_smul a v

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem literalDp_germ (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair)
    {f g : E4 → F} {x : E4} (h : f =ᶠ[𝓝 x] g) :
    literalDp A B G H f x = literalDp A B G H g x := by
  obtain ⟨U, heq, hU, hx⟩ := eventually_nhds_iff.mp h
  exact literalDp_eq_on A B G H hU heq hx

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem literalDp_zero (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair) (x : E4) :
    literalDp A B G H (fun _ => (0 : F)) x = 0 := by
  simp [literalDp, literalD, linearAction, pd]
  change (G x) (0 : Pair) = 0
  exact map_zero _

private def literalSigma (A : Bool → Fin 4 → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair)
    (b : E4 → ℝ) (x : E4) (v : F) : F :=
  let z := WithLp.ofLp (H x v)
  G x (WithLp.toLp 2
    (∑ i : Fin 4, pd b i x • A true i x z.2,
     ∑ i : Fin 4, pd b i x • A false i x z.1))

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem literalSigma_const_germ (A : Bool → Fin 4 → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair)
    {b : E4 → ℝ} {x : E4} {a : ℝ} (h : b =ᶠ[𝓝 x] (fun _ => a)) (v : F) :
    literalSigma A G H b x v = 0 := by
  have hd : fderiv ℝ b x = 0 := by
    rw [h.fderiv_eq]
    exact fderiv_const_apply a
  simp [literalSigma, hd, pd]
  change (G x) (0 : Pair) = 0
  exact map_zero _

private abbrev jpd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : Z → X) (i : Fin 4) (w : Z) : X :=
  fderiv ℝ f w (dir i, (0 : E4))

private theorem joint_differentiable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set Z} (hU : IsOpen U) {f : Z → X}
    (hf : ContDiffOn ℝ ∞ f U) {w : Z} (hw : w ∈ U) : DifferentiableAt ℝ f w :=
  (hf.differentiableOn (by simp) w hw).differentiableAt (hU.mem_nhds hw)

private theorem joint_pd_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set Z} (hU : IsOpen U) {f : Z → X}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) : ContDiffOn ℝ ∞ (jpd f i) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2.clm_apply contDiffOn_const

private theorem slice_pd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Z → X} {w : Z} (hf : DifferentiableAt ℝ f w) (i : Fin 4) :
    pd (fun x : E4 => f (x, w.2)) i w.1 = jpd f i w := by
  have hs := fderiv_comp w.1 (show DifferentiableAt ℝ f (sliceMap w.2 w.1) from hf)
      ((sliceMap_smooth w.2).differentiable (by simp) w.1)
  have h := congrArg (fun D : E4 →L[ℝ] X => D (dir i)) hs
  change pd (fun x : E4 => f (x, w.2)) i w.1 =
      fderiv ℝ f w (fderiv ℝ (sliceMap w.2) w.1 (dir i)) at h
  simpa only [sliceMap_fderiv] using h

private def jointSymbol (P : @symbolF F _ _) (b : Z → ℝ) (w : Z) : F →L[ℂ] F :=
  ∑ i : Fin 4, jpd b i w • P i w.1

private theorem jointSymbol_smooth {P : @symbolF F _ _} {O : Set E4} {V : Set Z}
    (hV : IsOpen V) (hVO : MapsTo Prod.fst V O) (hP : ∀ i, ContDiffOn ℝ ∞ (P i) O)
    {b : Z → ℝ} (hb : ContDiffOn ℝ ∞ b V) :
    ContDiffOn ℝ ∞ (jointSymbol P b) V :=
  ContDiffOn.sum fun i _ =>
    (joint_pd_smooth hV hb i).smul ((hP i).comp contDiff_fst.contDiffOn hVO)

private theorem literalSigma_slice (A : Bool → Fin 4 → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair)
    {b : Z → ℝ} {w : Z} (hb : DifferentiableAt ℝ b w) (v : F) :
    literalSigma A G H (fun x => b (x, w.2)) w.1 v =
      jointSymbol (projectedPrincipal A G H) b w v := by
  let z := H w.1 v
  let D (i : Fin 4) := pairCombine (A true i w.1) (A false i w.1)
  have hp :
      (WithLp.toLp 2
        (∑ i : Fin 4, jpd b i w • A true i w.1 (WithLp.ofLp z).2,
         ∑ i : Fin 4, jpd b i w • A false i w.1 (WithLp.ofLp z).1) : Pair) =
        ∑ i : Fin 4, jpd b i w • D i z := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ Spin Spin).injective
    apply Prod.ext
    · change _ = pairFst (∑ i : Fin 4, jpd b i w • D i z)
      simp only [map_sum, real_map_smul, D, pairCombine_fst]
      rfl
    · change _ = pairSnd (∑ i : Fin 4, jpd b i w • D i z)
      simp only [map_sum, real_map_smul, D, pairCombine_snd]
      rfl
  unfold literalSigma
  simp only [slice_pd hb]
  change G w.1 (WithLp.toLp 2 _) = _
  rw [hp]
  simp [jointSymbol, projectedPrincipal, D, z, map_sum, sum_apply]

omit [IsScalarTower ℝ ℂ F] in
private theorem jointAction_germ {P : @symbolF F _ _} {L : E4 → F →L[ℂ] F}
    {f g : Z → F} {w : Z} (h : f =ᶠ[𝓝 w] g) :
    jointAction P L f w = jointAction P L g w := by
  simp only [jointAction, h.fderiv_eq, h.eq_of_nhds]

private theorem jointAction_real_mul {P : @symbolF F _ _} {L : E4 → F →L[ℂ] F}
    {b : Z → ℝ} {f : Z → F} {w : Z}
    (hb : DifferentiableAt ℝ b w) (hf : DifferentiableAt ℝ f w) :
    jointAction P L (fun z => b z • f z) w =
      b w • jointAction P L f w + jointSymbol P b w (f w) := by
  simp only [jointAction, jointSymbol, fderiv_fun_smul hb hf, add_apply, smul_apply, smulRight_apply,
    map_add, real_map_smul, sum_apply, Finset.sum_add_distrib, Finset.smul_sum, smul_add]
  abel

end CutoffCalculus

run_cmd mark "LITERAL_PROJECTED_PRODUCT_RULE_AND_ZERO_GERMS"

private def gaussian (φ : Z → ℝ) (t : ℝ) (w : Z) : ℝ :=
  ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ w) / t)

private theorem gaussian_nonnegative (φ : Z → ℝ) (t : ℝ) (w : Z) :
    0 ≤ gaussian φ t w :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_nonneg _)

private theorem gaussian_smooth {φ : Z → ℝ} {V : Set Z}
    (hφ : ContDiffOn ℝ ∞ φ V) (t : ℝ) : ContDiffOn ℝ ∞ (gaussian φ t) V := by
  unfold gaussian
  exact contDiffOn_const.mul ((hφ.neg.div_const t).exp)

private theorem gaussian_partial {φ : Z → ℝ} {w : Z}
    (hφ : DifferentiableAt ℝ φ w) (t : ℝ) (i : Fin 4) :
    jpd (gaussian φ t) i w = -(gaussian φ t w / t) * jpd φ i w := by
  let c : ℝ := ((4 * Real.pi * t) ^ 2)⁻¹
  let q : ℝ := -t⁻¹
  have hArg : DifferentiableAt ℝ (fun z => q • φ z) w := hφ.const_smul q
  have hExp : DifferentiableAt ℝ (fun z => Real.exp (q • φ z)) w := hArg.exp
  have hEq (z : Z) : q • φ z = -(φ z) / t := by
    simp [q, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hFun : gaussian φ t = fun z => c • Real.exp (q • φ z) := by
    funext z
    rw [hEq]
    rfl
  unfold jpd
  rw [hFun, fderiv_fun_const_smul hExp c, fderiv_exp hArg, fderiv_fun_const_smul hφ q]
  simp only [hEq, smul_apply, smul_eq_mul]
  dsimp only [q]
  simp only [div_eq_mul_inv]
  ring

private theorem gaussian_over_time {φ : Z → ℝ} {w : Z} {t a : ℝ}
    (ht : 0 < t) (ha : a ≤ φ w) :
    gaussian φ t w / t ≤ ((4 * Real.pi) ^ 2)⁻¹ * (t ^ 3)⁻¹ * Real.exp (-a / t) := by
  have hExp : Real.exp (-(φ w) / t) ≤ Real.exp (-a / t) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ha) ht.le)
  have hScale : ∀ r : ℝ, ((4 * Real.pi * t) ^ 2)⁻¹ * r / t =
      ((4 * Real.pi) ^ 2)⁻¹ * (t ^ 3)⁻¹ * r := by
    intro r
    field_simp [ht.ne', Real.pi_ne_zero]
  unfold gaussian
  rw [hScale]
  exact mul_le_mul_of_nonneg_left hExp
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (inv_nonneg.mpr (pow_nonneg ht.le _)))

section MatrixCalculus

variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

private abbrev Mat := F →L[ℂ] F

private def matrixAction (P : @symbolF F _ _) (L : E4 → @Mat F _ _)
    (Q : Z → @Mat F _ _) (w : Z) : @Mat F _ _ :=
  (∑ i : Fin 4, (P i w.1).comp (jpd Q i w)) + (L w.1).comp (Q w)

private theorem matrixAction_eval (P : @symbolF F _ _) (L : E4 → @Mat F _ _)
    {Q : Z → @Mat F _ _} {w : Z} (hQ : DifferentiableAt ℝ Q w) (v : F) :
    jointAction P L (fun z => Q z v) w = matrixAction P L Q w v := by
  let eval : @Mat F _ _ →L[ℝ] F := (ContinuousLinearMap.apply ℂ F v).restrictScalars ℝ
  have hd (i : Fin 4) : jpd (fun z => Q z v) i w = (jpd Q i w) v :=
    congrArg (fun f : Z →L[ℝ] F => f (dir i, (0 : E4)))
      (eval.hasFDerivAt.comp w hQ.hasFDerivAt).fderiv
  simp only [jointAction, matrixAction, sum_apply, comp_apply, add_apply, hd]

private theorem gaussian_action (P : @symbolF F _ _) (L : E4 → @Mat F _ _)
    {Q : Z → @Mat F _ _} {φ : Z → ℝ} {V : Set Z} (hV : IsOpen V)
    (hφ : ContDiffOn ℝ ∞ φ V) (hQ : ContDiffOn ℝ ∞ Q V)
    {w : Z} (hw : w ∈ V) (t : ℝ) (v : F) :
    jointAction P L (fun z => gaussian φ t z • Q z v) w =
      gaussian φ t w • matrixAction P L Q w v -
        (gaussian φ t w / t) • jointSymbol P φ w (Q w v) := by
  have hg := joint_differentiable hV (gaussian_smooth hφ t) hw
  have hv := joint_differentiable hV (smooth_apply hQ
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Z => v) V)) hw
  have hφ' := joint_differentiable hV hφ hw
  have hSymbol :
      jointSymbol P (gaussian φ t) w (Q w v) =
        -(gaussian φ t w / t) • jointSymbol P φ w (Q w v) := by
    simp only [jointSymbol, sum_apply, smul_apply, gaussian_partial hφ' t,
      Finset.smul_sum, smul_smul]
  rw [jointAction_real_mul hg hv, matrixAction_eval P L (joint_differentiable hV hQ hw), hSymbol]
  rw [neg_smul, sub_eq_add_neg]

private abbrev TZ := ℝ × Z

private def paramMatrixAction (P : @symbolF F _ _) (L : E4 → @Mat F _ _)
    (Q : TZ → @Mat F _ _) (z : TZ) : @Mat F _ _ :=
  (∑ i : Fin 4, (P i z.2.1).comp (fderiv ℝ Q z (0, (dir i, 0)))) +
    (L z.2.1).comp (Q z)

private theorem paramMatrixAction_smooth
    {P : @symbolF F _ _} {L : E4 → @Mat F _ _} {O : Set E4} {V : Set Z}
    (hV : IsOpen V) (hVO : MapsTo Prod.fst V O)
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i) O) (hL : ContDiffOn ℝ ∞ L O)
    {Q : TZ → @Mat F _ _} (hQ : ContDiffOn ℝ ∞ Q (univ ×ˢ V)) :
    ContDiffOn ℝ ∞ (paramMatrixAction P L Q) (univ ×ˢ V) := by
  have hLeft : ContDiff ℝ ∞ (fun z : TZ => z.2.1) := contDiff_fst.comp contDiff_snd
  have hMaps : MapsTo (fun z : TZ => z.2.1) (univ ×ˢ V) O := fun _ hz => hVO hz.2
  have hOpen : IsOpen ((univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV
  have hQ' := ((contDiffOn_infty_iff_fderiv_of_isOpen hOpen).1 hQ).2
  exact (ContDiffOn.sum fun i _ =>
    smooth_comp ((hP i).comp hLeft.contDiffOn hMaps) (hQ'.clm_apply contDiffOn_const)).add
      (smooth_comp (hL.comp hLeft.contDiffOn hMaps) hQ)

private theorem paramMatrixAction_slice (P : @symbolF F _ _) (L : E4 → @Mat F _ _)
    {Q : TZ → @Mat F _ _} {V : Set Z} (hV : IsOpen V)
    (hQ : ContDiffOn ℝ ∞ Q (univ ×ˢ V)) {w : Z} (hw : w ∈ V) (t : ℝ) :
    matrixAction P L (fun z => Q (t, z)) w = paramMatrixAction P L Q (t, w) := by
  let I : Z →L[ℝ] TZ := ContinuousLinearMap.inr ℝ ℝ Z
  have hMap : HasFDerivAt (fun z : Z => (t, z)) I w := by
    have heq : (fun z : Z => I z + (t, (0 : Z))) = fun z => (t, z) := by
      funext z
      simp [I]
    simpa only [heq] using I.hasFDerivAt.add_const (t, (0 : Z))
  have hOpen : IsOpen ((univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV
  have hd := (hQ.differentiableOn (by simp) (t,w) ⟨mem_univ _, hw⟩).differentiableAt
      (hOpen.mem_nhds ⟨mem_univ _, hw⟩)
  have hDeriv : fderiv ℝ (fun z => Q (t, z)) w = (fderiv ℝ Q (t,w)).comp I :=
    (hd.hasFDerivAt.comp w hMap).fderiv
  simp [matrixAction, paramMatrixAction, jpd, hDeriv, I]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem compact_op_bound {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {Q : X → @Mat F _ _} (hQ : ContinuousOn Q K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖Q x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := (hK.image_of_continuousOn hQ).isBounded.exists_pos_norm_le
  exact ⟨C, hC, fun x hx => h (Q x) ⟨x, hx, rfl⟩⟩

end MatrixCalculus

run_cmd mark "GAUSSIAN_FACTOR_AND_SMOOTH_OPERATOR_COEFFICIENTS"

section CutoffResidual

variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

private theorem slice_germ {X : Type*} {f g : Z → X} {w : Z}
    (h : f =ᶠ[𝓝 w] g) :
    (fun x : E4 => f (x, w.2)) =ᶠ[𝓝 w.1] (fun x : E4 => g (x, w.2)) :=
  h.comp_tendsto ((sliceMap_smooth w.2).continuous.tendsto w.1)

private theorem product_square
    (P : @symbolF F _ _) (L : E4 → @Mat F _ _)
    {V : Set Z} (hV : IsOpen V) {χ : Z → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {f : Z → F} (hf : ContDiffOn ℝ ∞ f V)
    (hJ : ContDiffOn ℝ ∞ (jointAction P L f) V)
    (hC : ContDiffOn ℝ ∞ (jointSymbol P χ) V)
    {w : Z} (hw : w ∈ V) :
    jointAction P L (jointAction P L (fun z => χ z • f z)) w =
      χ w • jointAction P L (jointAction P L f) w +
        (jointSymbol P χ w (jointAction P L f w) +
          jointAction P L (fun z => jointSymbol P χ z (f z)) w) := by
  let D := jointAction P L
  let Q := jointSymbol P χ
  have hFirst : D (fun z => χ z • f z) =ᶠ[𝓝 w]
      (fun z => χ z • D f z + Q z (f z)) := by
    filter_upwards [hV.mem_nhds hw] with z hz
    exact jointAction_real_mul (hχ.differentiable (by simp) z) (joint_differentiable hV hf hz)
  have h1 := joint_differentiable hV (hχ.contDiffOn.smul hJ) hw
  have h2 := joint_differentiable hV (smooth_apply hC hf) hw
  change D (D (fun z => χ z • f z)) w = χ w • D (D f) w + (Q w (D f w) + D _ w)
  calc
    _ = D (fun z => χ z • D f z + Q z (f z)) w := jointAction_germ hFirst
    _ = D (fun z => χ z • D f z) w + D (fun z => Q z (f z)) w := jointAction_add h1 h2
    _ = _ := by
      rw [show D (fun z => χ z • D f z) w = χ w • D (D f) w + Q w (D f w) from
        jointAction_real_mul (hχ.differentiable (by simp) w) (joint_differentiable hV hJ hw)]
      exact add_assoc _ _ _

private theorem literal_cutoff_error_zero
    (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair)
    {b : E4 → ℝ} {x : E4} {a : ℝ} (hb : b =ᶠ[𝓝 x] fun _ => a)
    (f : E4 → F) :
    literalSigma Ac G H b x (literalDp Ac Bc G H f x) +
      literalDp Ac Bc G H (fun y => literalSigma Ac G H b y (f y)) x = 0 := by
  have hFirst := literalSigma_const_germ Ac G H hb (literalDp Ac Bc G H f x)
  have hSecond : (fun y => literalSigma Ac G H b y (f y)) =ᶠ[𝓝 x] fun _ => 0 :=
    hb.eventuallyEq_nhds.mono fun y hy => literalSigma_const_germ Ac G H hy (f y)
  rw [hFirst, literalDp_germ Ac Bc G H hSecond, literalDp_zero, add_zero]

private theorem literal_square_zero
    (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair)
    {f : E4 → F} {x : E4} (hf : f =ᶠ[𝓝 x] fun _ => 0) :
    literalDp Ac Bc G H (literalDp Ac Bc G H f) x = 0 := by
  have hD : literalDp Ac Bc G H f =ᶠ[𝓝 x] (fun _ => 0) :=
    hf.eventuallyEq_nhds.mono fun y hy =>
      (literalDp_germ Ac Bc G H hy).trans (literalDp_zero Ac Bc G H y)
  rw [literalDp_germ Ac Bc G H hD, literalDp_zero]

private theorem joint_error_gaussian
    (P : @symbolF F _ _) (L : E4 → @Mat F _ _)
    {V : Set Z} (hV : IsOpen V) {φ : Z → ℝ} (hφ : ContDiffOn ℝ ∞ φ V)
    {C : Z → @Mat F _ _} {Q : Z → @Mat F _ _}
    (hQ : ContDiffOn ℝ ∞ Q V)
    (hCQ : ContDiffOn ℝ ∞ (fun z => (C z).comp (Q z)) V)
    {w : Z} (hw : w ∈ V) {t : ℝ} (ht : 0 < t) (v : F) :
    C w (jointAction P L (fun z => gaussian φ t z • Q z v) w) +
      jointAction P L (fun z => C z (gaussian φ t z • Q z v)) w =
    (gaussian φ t w / t) •
      (t • (C w (matrixAction P L Q w v) +
        matrixAction P L (fun z => (C z).comp (Q z)) w v) -
        (C w (jointSymbol P φ w (Q w v)) + jointSymbol P φ w (C w (Q w v)))) := by
  have hFactor : (fun z => C z (gaussian φ t z • Q z v)) =
      (fun z => gaussian φ t z • ((C z).comp (Q z)) v) := by
    funext z
    exact real_map_smul (C z) _ _
  rw [hFactor, gaussian_action P L hV hφ hQ hw t v, gaussian_action P L hV hφ hCQ hw t v]
  simp only [map_sub, real_map_smul, smul_sub, smul_add, smul_smul, comp_apply]
  rw [div_mul_cancel₀ _ ht.ne']
  abel

end CutoffResidual

run_cmd mark "PROJECTED_SQUARE_AND_CUTOFF_ERROR_FACTORIZATION"


section UniformBounds

variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

private theorem fixed_time_smooth {V : Set Z} {Q : TZ → @Mat F _ _}
    (hQ : ContDiffOn ℝ ∞ Q (univ ×ˢ V)) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun w => Q (t, w)) V :=
  hQ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hw => ⟨mem_univ t, hw⟩)

private theorem joint_error_representation
    {P : @symbolF F _ _} {L : E4 → @Mat F _ _} {O : Set E4} {V : Set Z}
    (hV : IsOpen V) (hVO : MapsTo Prod.fst V O)
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i) O) (hL : ContDiffOn ℝ ∞ L O)
    {χ φ : Z → ℝ} (hχ : ContDiffOn ℝ ∞ χ V) (hφ : ContDiffOn ℝ ∞ φ V)
    {Q : TZ → @Mat F _ _} (hQ : ContDiffOn ℝ ∞ Q (univ ×ˢ V)) :
    ∃ Amp : TZ → @Mat F _ _, ContDiffOn ℝ ∞ Amp (univ ×ˢ V) ∧
      ∀ t > (0 : ℝ), ∀ w ∈ V, ∀ v : F,
        jointSymbol P χ w (jointAction P L (fun z => gaussian φ t z • Q (t,z) v) w) +
          jointAction P L (fun z => jointSymbol P χ z (gaussian φ t z • Q (t,z) v)) w =
          (gaussian φ t w / t) • Amp (t,w) v := by
  let C := jointSymbol P χ
  let B := jointSymbol P φ
  let Qχ : TZ → @Mat F _ _ := fun z => (C z.2).comp (Q z)
  let X : TZ → @Mat F _ _ := fun z =>
    (C z.2).comp (paramMatrixAction P L Q z) + paramMatrixAction P L Qχ z
  let Y : TZ → @Mat F _ _ := fun z => (C z.2).comp ((B z.2).comp (Q z)) + (B z.2).comp (Qχ z)
  have hsnd : MapsTo Prod.snd (univ ×ˢ V : Set TZ) V := fun _ hz => hz.2
  have hC : ContDiffOn ℝ ∞ (fun z : TZ => C z.2) (univ ×ˢ V) :=
    (jointSymbol_smooth hV hVO hP hχ).comp contDiff_snd.contDiffOn hsnd
  have hB : ContDiffOn ℝ ∞ (fun z : TZ => B z.2) (univ ×ˢ V) :=
    (jointSymbol_smooth hV hVO hP hφ).comp contDiff_snd.contDiffOn hsnd
  have hQχ : ContDiffOn ℝ ∞ Qχ (univ ×ˢ V) := smooth_comp hC hQ
  have hX : ContDiffOn ℝ ∞ X (univ ×ˢ V) :=
    (smooth_comp hC (paramMatrixAction_smooth hV hVO hP hL hQ)).add
      (paramMatrixAction_smooth hV hVO hP hL hQχ)
  have hY : ContDiffOn ℝ ∞ Y (univ ×ˢ V) :=
    (smooth_comp hC (smooth_comp hB hQ)).add (smooth_comp hB hQχ)
  refine ⟨fun z => z.1 • X z - Y z, (contDiff_fst.contDiffOn.smul hX).sub hY, ?_⟩
  intro t ht w hw v
  have h := joint_error_gaussian P L hV hφ (fixed_time_smooth hQ t)
    (fixed_time_smooth hQχ t) hw ht v
  change _ = (gaussian φ t w / t) • ((t • X (t,w) - Y (t,w)) v)
  simpa only [X, Y, C, B, Qχ, paramMatrixAction_slice P L hV hQ hw t,
    paramMatrixAction_slice P L hV hQχ hw t, smul_apply, add_apply, sub_apply, comp_apply] using h

private theorem gaussian_uniform_bounds {V K A : Set Z} (hK : IsCompact K)
    (hKV : K ⊆ V) (hAK : A ⊆ K) {φ χ : Z → ℝ} {a : ℝ}
    (haφ : ∀ w ∈ A, a ≤ φ w)
    (hχ : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1) (hZero : ∀ w ∉ K, χ w = 0)
    {R : Z → @Mat F _ _} (hR : ContinuousOn R V) (k : ℕ)
    {Amp : TZ → @Mat F _ _} (hAmp : ContinuousOn Amp (univ ×ˢ V))
    {Err : ℝ → Z → F → F} (hOutside : ∀ t w v, w ∉ A → Err t w v = 0)
    (hInside : ∀ t > (0 : ℝ), ∀ w ∈ V, ∀ v, Err t w v = (gaussian φ t w / t) • Amp (t,w) v) :
    ∃ Cbound : ℝ, 0 ≤ Cbound ∧
      ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : Z) (v : F),
        ‖Err t w v‖ ≤ Cbound * (t ^ 3)⁻¹ * Real.exp (-a / t) * ‖v‖ ∧
        ‖(χ w * (gaussian φ t w * t ^ k)) • R w v‖ ≤
          Cbound * (gaussian φ t w * t ^ k) * ‖v‖ := by
  have hI : Icc (0 : ℝ) 1 ×ˢ K ⊆ univ ×ˢ V := fun z hz => ⟨mem_univ _, hKV hz.2⟩
  obtain ⟨M, hM, hAmpBound⟩ :=
    compact_op_bound (isCompact_Icc.prod hK) (hAmp.mono hI)
  obtain ⟨N, hN, hWBound⟩ := compact_op_bound hK (hR.mono hKV)
  let b : ℝ := ((4 * Real.pi) ^ 2)⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr (sq_nonneg _)
  let Cbound := M * b + N
  have hCb : 0 ≤ Cbound := add_nonneg (mul_nonneg hM.le hb) hN.le
  have hMb : M * b ≤ Cbound := le_add_of_nonneg_right hN.le
  have hNb : N ≤ Cbound := le_add_of_nonneg_left (mul_nonneg hM.le hb)
  refine ⟨Cbound, hCb, ?_⟩
  intro t ht ht1 w v
  let q := gaussian φ t w * t ^ k
  have hq : 0 ≤ q := mul_nonneg (gaussian_nonnegative _ _ _) (pow_nonneg ht.le _)
  have hg : 0 ≤ gaussian φ t w / t := div_nonneg (gaussian_nonnegative _ _ _) ht.le
  constructor
  · by_cases hw : w ∈ A
    · have hAK' := hAK hw
      have hAsset : (t,w) ∈ Icc (0 : ℝ) 1 ×ˢ K := ⟨⟨ht.le, ht1⟩, hAK'⟩
      have hEval : ‖Amp (t,w) v‖ ≤ M * ‖v‖ :=
        ((Amp (t,w)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hAmpBound _ hAsset) (norm_nonneg _))
      rw [hInside t ht w (hKV hAK') v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hg]
      calc
        _ ≤ (gaussian φ t w / t) * (M * ‖v‖) := mul_le_mul_of_nonneg_left hEval hg
        _ ≤ (b * (t ^ 3)⁻¹ * Real.exp (-a / t)) * (M * ‖v‖) :=
          mul_le_mul_of_nonneg_right (gaussian_over_time ht (haφ w hw)) (by positivity)
        _ = (M * b) * (t ^ 3)⁻¹ * Real.exp (-a / t) * ‖v‖ := by ring
        _ ≤ _ := by gcongr
    · rw [hOutside t w v hw, norm_zero]
      positivity
  · change ‖(χ w * q) • R w v‖ ≤ Cbound * q * ‖v‖
    by_cases hw : w ∈ K
    · have hχq : 0 ≤ χ w * q := mul_nonneg (hχ w).1 hq
      have hEval : ‖R w v‖ ≤ N * ‖v‖ :=
        ((R w).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hWBound w hw) (norm_nonneg _))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχq]
      calc
        _ ≤ (χ w * q) * (N * ‖v‖) := mul_le_mul_of_nonneg_left hEval hχq
        _ ≤ (1 * q) * (N * ‖v‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hχ w).2 hq) (by positivity)
        _ = N * q * ‖v‖ := by ring
        _ ≤ _ := by gcongr
    · rw [hZero w hw, zero_mul, zero_smul, norm_zero]
      positivity

end UniformBounds

run_cmd mark "COMPACT_MATRIX_BOUND_AND_EXACT_T_POW_NEG_THREE"


private def physicalCutoffClaim : Prop :=
    ∀ n : ℕ,
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Famb := EuclideanSpace ℂ (Fin (n+n))
    let M := Famb →L[ℂ] Famb
    let Z := E4 × E4
    ∀ (O : Set E4), IsOpen O →
    ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM)
      (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
    (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) →
    (∀ s, ContDiffOn ℝ ∞ (Bc s) O) →
    ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ H O →
    let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
      (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
    let Dloc := fun (f : E4 → Pair) (x : E4) =>
      (WithLp.toLp 2
        (act true (fun y => (WithLp.ofLp (f y)).2) x,
         act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
    let Dp := fun (f : E4 → Famb) (x : E4) => G x (Dloc (fun y => H y (f y)) x)
    let σ := fun (b : E4 → ℝ) (x : E4) (v : Famb) =>
      let u := WithLp.ofLp (H x v)
      G x (WithLp.toLp 2
        (∑ i : Fin 4, fderiv ℝ b x (S4StereographicMetric.basis i) • Ac true i x u.2,
         ∑ i : Fin 4, fderiv ℝ b x (S4StereographicMetric.basis i) • Ac false i x u.1))
    ∀ (c : Bool),
    let p := sphereMap c
    let φ := fun (w : Z) => (InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5)) ^ 2 / 4
    let gauss := fun (t : ℝ) (w : Z) =>
      ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ w) / t)
    ∀ (V K A : Set Z), IsOpen V → V ⊆ O ×ˢ O → IsCompact K → K ⊆ V → A ⊆ K →
    ContDiffOn ℝ ∞ φ V →
    ∀ (a : ℝ), 0 < a → (∀ w ∈ A, a ≤ φ w) →
    ∀ (χ : Z → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
    (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) →
    (∀ w : Z, w ∉ A →
      (fun x : E4 => χ (x, w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w)) →
    ∀ (U W : ℕ → Z → M),
    (∀ j, ContDiffOn ℝ ∞ (U j) V) →
    (∀ j, ContDiffOn ℝ ∞ (W j) V) →
    ∀ k : ℕ,
    let series := fun (t : ℝ) (w : Z) (v : Famb) =>
      ∑ j ∈ Finset.range (k + 1), (t ^ j) • U j w v
    let heat := fun (t : ℝ) (w : Z) (v : Famb) => gauss t w • series t w v
    let dt := fun (t : ℝ) (w : Z) (v : Famb) => gauss t w •
      (((-2) / t + φ w / t ^ 2) • series t w v +
        ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • U j w v)
    (∀ (t : ℝ), 0 < t → ∀ w ∈ V, ∀ v : Famb,
      HasDerivAt (fun s : ℝ => heat s w v) (dt t w v) t ∧
      dt t w v + Dp (Dp (fun x : E4 => heat t (x, w.2) v)) w.1 =
        (gauss t w * t ^ k) • W k w v) →
    let heatCut := fun (t : ℝ) (w : Z) (v : Famb) => χ w • heat t w v
    let error := fun (t : ℝ) (w : Z) (v : Famb) =>
      let b := fun x : E4 => χ (x, w.2)
      let f := fun x : E4 => heat t (x, w.2) v
      σ b w.1 (Dp f w.1) + Dp (fun x : E4 => σ b x (f x)) w.1
    (∀ (t : ℝ), 0 < t → ∀ v : Famb,
      ContDiff ℝ ∞ (fun w : Z => heatCut t w v)) ∧
    (∀ (t : ℝ) (w : Z) (v : Famb), w ∉ A → error t w v = 0) ∧
    (∀ (t : ℝ), 0 < t → ∀ (w : Z) (v : Famb),
      HasDerivAt (fun s : ℝ => heatCut s w v) (χ w • dt t w v) t ∧
      χ w • dt t w v + Dp (Dp (fun x : E4 => heatCut t (x, w.2) v)) w.1 =
        (χ w * (gauss t w * t ^ k)) • W k w v + error t w v) ∧
    ∃ Cbound : ℝ, 0 ≤ Cbound ∧
      ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : Z) (v : Famb),
        ‖error t w v‖ ≤ Cbound * (t ^ 3)⁻¹ * Real.exp (-a / t) * ‖v‖ ∧
        ‖(χ w * (gauss t w * t ^ k)) • W k w v‖ ≤
          Cbound * (gauss t w * t ^ k) * ‖v‖


private theorem zero_ambient_value (n : ℕ) (hn : n = 0)
    (x : EuclideanSpace ℂ (Fin (n + n))) : x = 0 := by
  subst n
  apply WithLp.ofLp_injective
  funext i
  exact Fin.elim0 i

private theorem physicalCutoffProof : physicalCutoffClaim := by
  unfold physicalCutoffClaim
  dsimp only
  intro n O hO Ac Bc G H hAc hBc hG hH c V K A hV hVO hK hKV hAK hφ a ha haφ
    χ hχ hSupp hχunit hχGerm U W hU hW k hUncut
  let F := EuclideanSpace ℂ (Fin (n+n))
  let M := F →L[ℂ] F
  let φ : Z → ℝ := fun w =>
    (InnerProductGeometry.angle (sphereMap c w.2 : E5) (sphereMap c w.1 : E5)) ^ 2 / 4
  let Q : TZ → M := fun z => ∑ j ∈ Finset.range (k + 1), z.1 ^ j • U j z.2
  let series (t : ℝ) (w : Z) (v : F) := ∑ j ∈ Finset.range (k + 1), t ^ j • U j w v
  let heat (t : ℝ) (w : Z) (v : F) := gaussian φ t w • series t w v
  let dt (t : ℝ) (w : Z) (v : F) := gaussian φ t w •
    (((-2) / t + φ w / t ^ 2) • series t w v +
      ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • U j w v)
  let heatCut (t : ℝ) (w : Z) (v : F) := χ w • heat t w v
  let Dp := literalDp Ac Bc G H
  let σ := literalSigma Ac G H
  let Err (t : ℝ) (w : Z) (v : F) :=
    let b := fun x : E4 => χ (x, w.2)
    let f := fun x : E4 => heat t (x, w.2) v
    σ b w.1 (Dp f w.1) + Dp (fun x : E4 => σ b x (f x)) w.1
  change (∀ t > (0 : ℝ), ∀ w ∈ V, ∀ v : F,
    HasDerivAt (fun s : ℝ => heat s w v) (dt t w v) t ∧
    dt t w v + Dp (Dp (fun x : E4 => heat t (x, w.2) v)) w.1 =
      (gaussian φ t w * t ^ k) • W k w v) at hUncut
  change (∀ t > (0 : ℝ), ∀ v : F, ContDiff ℝ ∞ (fun w => heatCut t w v)) ∧
    (∀ t w v, w ∉ A → Err t w v = 0) ∧
    (∀ t > (0 : ℝ), ∀ w v,
      HasDerivAt (fun s : ℝ => heatCut s w v) (χ w • dt t w v) t ∧
      χ w • dt t w v + Dp (Dp (fun x : E4 => heatCut t (x, w.2) v)) w.1 =
        (χ w * (gaussian φ t w * t ^ k)) • W k w v + Err t w v) ∧
    ∃ Cbound : ℝ, 0 ≤ Cbound ∧
      ∀ t > (0 : ℝ), t ≤ 1 → ∀ w v,
        ‖Err t w v‖ ≤ Cbound * (t ^ 3)⁻¹ * Real.exp (-a / t) * ‖v‖ ∧
        ‖(χ w * (gaussian φ t w * t ^ k)) • W k w v‖ ≤
          Cbound * (gaussian φ t w * t ^ k) * ‖v‖
  have hMaps : MapsTo Prod.fst V O := fun _ hw => (hVO hw).1
  have hφ' : ContDiffOn ℝ ∞ φ V := hφ
  let P := projectedPrincipal Ac G H
  let L := projectedLower Ac Bc G H
  let J := jointAction P L
  let Cχ := jointSymbol P χ
  obtain ⟨hP, hL⟩ := projected_coefficients_smooth hO hAc hBc hG hH
  have hCχ : ContDiffOn ℝ ∞ Cχ V := jointSymbol_smooth hV hMaps hP hχ.contDiffOn
  have hQ : ContDiffOn ℝ ∞ Q (univ ×ˢ V) := by
    exact ContDiffOn.sum fun j _ =>
      (contDiff_fst.pow j).contDiffOn.smul
        ((hU j).comp contDiff_snd.contDiffOn (fun _ hz => hz.2))
  have hQval (t : ℝ) (w : Z) (v : F) : Q (t,w) v = series t w v := by
    simp only [Q, series, sum_apply, smul_apply]
  have hHeat (t : ℝ) (v : F) : ContDiffOn ℝ ∞ (fun w => heat t w v) V := by
    simp only [heat, ← hQval t _ v]
    exact (gaussian_smooth hφ' t).smul (smooth_apply (fixed_time_smooth hQ t) contDiffOn_const)
  have hCut (t : ℝ) (v : F) : ContDiffOn ℝ ∞ (fun w => heatCut t w v) V :=
    hχ.contDiffOn.smul (hHeat t v)
  have hChiZero (w : Z) (hw : w ∉ K) : χ w = 0 := by
    by_contra h
    exact hw (hSupp (subset_tsupport χ h))
  have hCutZero (t : ℝ) (w : Z) (v : F) (hw : w ∉ K) :
      (fun z => heatCut t z v) =ᶠ[𝓝 w] (fun _ => 0) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with z hz
    change χ z • heat t z v = 0
    rw [hChiZero z hz, zero_smul]
  have hSmooth (t : ℝ) (v : F) : ContDiff ℝ ∞ (fun w => heatCut t w v) := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ V
    · exact (hCut t v).contDiffAt (hV.mem_nhds hw)
    · exact contDiffAt_const.congr_of_eventuallyEq (hCutZero t w v (fun h => hw (hKV h)))
  have hRead {f : Z → F} (hf : ContDiffOn ℝ ∞ f V) {w : Z} (hw : w ∈ V) :
      Dp (fun x => f (x, w.2)) w.1 = J f w :=
    literalDp_slice Ac Bc G H hV hMaps hH hf hw
  have hReadSquare {f : Z → F} (hf : ContDiffOn ℝ ∞ f V) {w : Z} (hw : w ∈ V) :
      Dp (Dp (fun x => f (x,w.2))) w.1 = J (J f) w := by
    have hNear : ∀ᶠ x in 𝓝 w.1, (x,w.2) ∈ V :=
      ((sliceMap_smooth w.2).continuous.tendsto w.1).eventually (hV.mem_nhds hw)
    have hEq : Dp (fun x => f (x,w.2)) =ᶠ[𝓝 w.1] fun x => J f (x,w.2) :=
      hNear.mono fun x hx => hRead hf (w := (x,w.2)) hx
    exact (literalDp_germ Ac Bc G H hEq).trans
      (hRead (jointAction_smooth hV hMaps hP hL hf) hw)
  have hErrorZero (t : ℝ) (w : Z) (v : F) (hw : w ∉ A) : Err t w v = 0 :=
    literal_cutoff_error_zero Ac Bc G H (hχGerm w hw) _
  have hErrorLocal (t : ℝ) (w : Z) (v : F) (hw : w ∈ V) :
      Err t w v = Cχ w (J (fun z => heat t z v) w) +
        J (fun z => Cχ z (heat t z v)) w := by
    have hSigmaNear :
        (fun x => σ (fun y => χ (y,w.2)) x (heat t (x,w.2) v)) =ᶠ[𝓝 w.1]
          (fun x => Cχ (x,w.2) (heat t (x,w.2) v)) :=
      Filter.Eventually.of_forall fun x =>
        literalSigma_slice Ac G H (hχ.differentiable (by simp) (x,w.2)) _
    change σ (fun x => χ (x,w.2)) w.1 (Dp (fun x => heat t (x,w.2) v) w.1) +
      Dp (fun x => σ (fun y => χ (y,w.2)) x (heat t (x,w.2) v)) w.1 = _
    have hFirst : σ (fun x => χ (x,w.2)) w.1 (Dp (fun x => heat t (x,w.2) v) w.1) =
        Cχ w (Dp (fun x => heat t (x,w.2) v) w.1) :=
      literalSigma_slice Ac G H (hχ.differentiable (by simp) w) _
    have hSecond : Dp (fun x => σ (fun y => χ (y,w.2)) x (heat t (x,w.2) v)) w.1 =
        Dp (fun x => Cχ (x,w.2) (heat t (x,w.2) v)) w.1 :=
      literalDp_germ Ac Bc G H hSigmaNear
    rw [hFirst, hSecond, hRead (hHeat t v) hw, hRead (smooth_apply hCχ (hHeat t v)) hw]
  refine ⟨fun t _ v => hSmooth t v, hErrorZero, ?_, ?_⟩
  · intro t ht w v
    by_cases hw : w ∈ V
    · obtain ⟨hTime, hEquation⟩ := hUncut t ht w hw v
      refine ⟨hTime.const_smul (χ w), ?_⟩
      have hSquare := product_square P L hV hχ (hHeat t v)
        (jointAction_smooth hV hMaps hP hL (hHeat t v)) hCχ hw
      change J (J (fun z => heatCut t z v)) w =
        χ w • J (J (fun z => heat t z v)) w +
          (Cχ w (J (fun z => heat t z v) w) + J (fun z => Cχ z (heat t z v)) w) at hSquare
      rw [hReadSquare (hCut t v) hw, hSquare, ← hReadSquare (hHeat t v) hw,
        ← hErrorLocal t w v hw, ← add_assoc, ← smul_add, hEquation, smul_smul]
    · have hwK : w ∉ K := fun h => hw (hKV h)
      have hwA : w ∉ A := fun h => hwK (hAK h)
      have hLeft := literal_square_zero Ac Bc G H (slice_germ (hCutZero t w v hwK))
      change Dp (Dp (fun x : E4 => heatCut t (x,w.2) v)) w.1 = 0 at hLeft
      have hTime : HasDerivAt (fun s : ℝ => heatCut s w v) (χ w • dt t w v) t := by
        simpa only [heatCut, hChiZero w hwK, zero_smul] using (hasDerivAt_const t (0 : F))
      refine ⟨hTime, ?_⟩
      simp only [hChiZero w hwK, hLeft, hErrorZero t w v hwA, zero_mul, zero_smul, add_zero]
  · by_cases hn : n = 0
    · refine ⟨0, le_rfl, ?_⟩
      intro t ht ht1 w v
      have hE : Err t w v = 0 := zero_ambient_value n hn _
      have hW0 : W k w v = 0 := zero_ambient_value n hn _
      simp [hE, hW0]
    · obtain ⟨Amp, hAmp, hRep⟩ :=
        joint_error_representation hV hMaps hP hL hχ.contDiffOn hφ' hQ
      have hErrAmp (t : ℝ) (ht : 0 < t) (w : Z) (hw : w ∈ V) (v : F) :
          Err t w v = (gaussian φ t w / t) • Amp (t,w) v := by
        rw [hErrorLocal t w v hw]
        simpa only [heat, hQval] using hRep t ht w hw v
      exact gaussian_uniform_bounds hK hKV hAK haφ hχunit hChiZero
        (hW k).continuousOn k hAmp.continuousOn hErrorZero hErrAmp

run_cmd mark "ACTUAL_ORIGINAL_RESIDUAL_AND_COMMON_BOUND"

theorem actual_projected_gaussian_cutoff_has_exact_residual_and_exponential_annular_error :
    physicalCutoffClaim := physicalCutoffProof

run_cmd mark "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianCutoffResidual

