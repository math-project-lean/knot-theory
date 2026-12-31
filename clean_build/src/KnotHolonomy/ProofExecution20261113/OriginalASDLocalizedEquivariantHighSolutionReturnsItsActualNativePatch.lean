import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch

universe u

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Word := List (Fin 4)
private abbrev basisDir (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev AdF := EuclideanSpace ℝ (Fin (Module.finrank ℝ Ad))
private abbrev Cf0 := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E4) Ad
private abbrev ScalarCoord := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ Ad) 0)

private abbrev dirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F :=
  fderiv ℝ f x (basisDir i)

private abbrev wordDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Word) (f : E4 → F) : E4 → F :=
  w.foldr dirDeriv f

private def orderedSplits (w : Word) : List (Word × Word) :=
  w.foldr (fun i s => (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])]

private theorem wordDeriv_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (w : Word) :
    ContDiff ℝ ∞ (wordDeriv w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem wordDeriv_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (w : Word) :
    wordDeriv w (L ∘ f) = L ∘ wordDeriv w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    change dirDeriv i (wordDeriv w (L ∘ f)) x = L (dirDeriv i (wordDeriv w f) x)
    rw [ih]
    have hD := L.hasFDerivAt.comp x ((wordDeriv_smooth hf w).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun T : E4 →L[ℝ] G => T (basisDir i)) hD.fderiv

private theorem wordDeriv_translate_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : E4) {f : E4 → F} (hf : ContDiff ℝ ∞ f) (w : Word) :
    wordDeriv w (fun x => f (x - x₀)) = fun x => wordDeriv w f (x - x₀) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    change dirDeriv i (wordDeriv w (fun y => f (y - x₀))) x = dirDeriv i (wordDeriv w f) (x - x₀)
    rw [ih]
    have hSub : HasFDerivAt (fun y : E4 => y - x₀) (ContinuousLinearMap.id ℝ E4) x :=
      (hasFDerivAt_id x).sub_const x₀
    have hComp := (((wordDeriv_smooth hf w).differentiable (by simp) (x - x₀)).hasFDerivAt).comp x hSub
    have hF : fderiv ℝ (fun y => wordDeriv w f (y - x₀)) x = fderiv ℝ (wordDeriv w f) (x - x₀) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hComp.fderiv
    exact congrArg (fun T : E4 →L[ℝ] F => T (basisDir i)) hF

private theorem list_sum_contDiff {α F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : List α) (g : α → E4 → F) (hg : ∀ a ∈ s, ContDiff ℝ ∞ (g a)) :
    ContDiff ℝ ∞ (fun y => (s.map (fun a => g a y)).sum) := by
  induction s with
  | nil => exact contDiff_const
  | cons b s' ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hg b List.mem_cons_self).add (ih fun c hc => hg c (List.mem_cons_of_mem _ hc))

private theorem dirDeriv_list_sum {α F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : List α) (g : α → E4 → F) (hg : ∀ a ∈ s, ContDiff ℝ ∞ (g a)) (i : Fin 4) (x : E4) :
    dirDeriv i (fun y => (s.map (fun a => g a y)).sum) x =
      (s.map (fun a => dirDeriv i (g a) x)).sum := by
  induction s with
  | nil =>
    change fderiv ℝ (fun _ : E4 => (0 : F)) x (basisDir i) = 0
    simp
  | cons a s ih =>
    have ha : ContDiff ℝ ∞ (g a) := hg a List.mem_cons_self
    have hs : ∀ b ∈ s, ContDiff ℝ ∞ (g b) := fun b hb => hg b (List.mem_cons_of_mem _ hb)
    have hTail : ContDiff ℝ ∞ (fun y => (s.map (fun b => g b y)).sum) := list_sum_contDiff s g hs
    simp only [List.map_cons, List.sum_cons]
    have hAdd := (ha.differentiable (by simp) x).hasFDerivAt.fun_add
      (hTail.differentiable (by simp) x).hasFDerivAt
    have hStep : dirDeriv i (fun y => g a y + (s.map (fun b => g b y)).sum) x =
        dirDeriv i (g a) x + dirDeriv i (fun y => (s.map (fun b => g b y)).sum) x := by
      change fderiv ℝ (fun y => g a y + (s.map (fun b => g b y)).sum) x (basisDir i) = _
      rw [hAdd.fderiv]
      rfl
    rw [hStep, ih hs]

private theorem list_sum_add {α F : Type*} [AddCommMonoid F]
    (s : List α) (a b : α → F) :
    (s.map (fun p => a p + b p)).sum = (s.map a).sum + (s.map b).sum := by
  induction s with
  | nil => simp
  | cons p s ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

private theorem wordDeriv_clm_apply_leibniz {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : E4 → F →L[ℝ] G) (hM : ContDiff ℝ ∞ M) (f : E4 → F) (hf : ContDiff ℝ ∞ f)
    (w : Word) (x : E4) :
    wordDeriv w (fun y => M y (f y)) x =
      ((orderedSplits w).map (fun p => wordDeriv p.1 M x (wordDeriv p.2 f x))).sum := by
  induction w generalizing x with
  | nil =>
    change M x (f x) = M x (f x) + 0
    rw [add_zero]
  | cons i w ih =>
    have hEq : wordDeriv w (fun y => M y (f y)) =
        fun y => ((orderedSplits w).map (fun p => wordDeriv p.1 M y (wordDeriv p.2 f y))).sum :=
      funext ih
    change dirDeriv i (wordDeriv w (fun y => M y (f y))) x = _
    rw [hEq, dirDeriv_list_sum (orderedSplits w)
      (fun p y => wordDeriv p.1 M y (wordDeriv p.2 f y))
      (fun p _ => (wordDeriv_smooth hM p.1).clm_apply (wordDeriv_smooth hf p.2)) i x]
    have hTerm (p : Word × Word) :
        dirDeriv i (fun y => wordDeriv p.1 M y (wordDeriv p.2 f y)) x =
          wordDeriv (i :: p.1) M x (wordDeriv p.2 f x) +
            wordDeriv p.1 M x (wordDeriv (i :: p.2) f x) := by
      have hProd := ((wordDeriv_smooth hM p.1).differentiable (by simp) x).hasFDerivAt.clm_apply
        ((wordDeriv_smooth hf p.2).differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ (fun y => wordDeriv p.1 M y (wordDeriv p.2 f y)) x (basisDir i) = _
      rw [hProd.fderiv]
      change wordDeriv p.1 M x (wordDeriv (i :: p.2) f x) +
          wordDeriv (i :: p.1) M x (wordDeriv p.2 f x) = _
      rw [add_comm]
    simp_rw [hTerm]
    rw [list_sum_add]
    change _ = (((orderedSplits w).map (fun p => (i :: p.1, p.2)) ++
        (orderedSplits w).map (fun p => (p.1, i :: p.2))).map
        (fun p => wordDeriv p.1 M x (wordDeriv p.2 f x))).sum
    simp only [List.map_append, List.sum_append, List.map_map]
    rfl

private theorem orderedSplits_lengths (w : Word) (p : Word × Word)
    (hp : p ∈ orderedSplits w) : p.1.length ≤ w.length ∧ p.2.length ≤ w.length := by
  induction w generalizing p with
  | nil =>
    have h : p = ([], []) := List.mem_singleton.mp hp
    subst h
    exact ⟨le_rfl, le_rfl⟩
  | cons i w ih =>
    change p ∈ (orderedSplits w).map (fun q => (i :: q.1, q.2)) ++
      (orderedSplits w).map (fun q => (q.1, i :: q.2)) at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨Nat.succ_le_succ (ih q hq).1, Nat.le_succ_of_le (ih q hq).2⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨Nat.le_succ_of_le (ih q hq).1, Nat.succ_le_succ (ih q hq).2⟩

private def restrictLp {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ ν : Measure X} (h : ν ≤ μ) :
    Lp F 2 μ →L[ℝ] Lp F 2 ν := by
  let R₀ (f : Lp F 2 μ) := ((Lp.memLp f).mono_measure h).toLp f
  have hTo (f : Lp F 2 μ) : (R₀ f : X → F) =ᵐ[ν] f := ((Lp.memLp f).mono_measure h).coeFn_toLp
  let L : Lp F 2 μ →ₗ[ℝ] Lp F 2 ν :=
    { toFun := R₀
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hTo (f + g), hTo f, hTo g, Lp.coeFn_add (R₀ f) (R₀ g),
          ae_mono h (Lp.coeFn_add f g)] with x hfg hf hg hν hμ
        exact hfg.trans (hμ.trans ((congrArg₂ (· + ·) hf hg).symm.trans hν.symm))
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [hTo (c • f), hTo f, Lp.coeFn_smul c (R₀ f),
          ae_mono h (Lp.coeFn_smul c f)] with x hcf hf hν hμ
        exact hcf.trans (hμ.trans ((congrArg (c • ·) hf).symm.trans hν.symm)) }
  exact L.mkContinuous 1 fun f => by
    change ‖R₀ f‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_mono_measure f h)

private theorem restrictLp_coeFn {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ ν : Measure X} (h : ν ≤ μ) (f : Lp F 2 μ) :
    (restrictLp h f : X → F) =ᵐ[ν] f :=
  ((Lp.memLp f).mono_measure h).coeFn_toLp

private theorem restrictLp_norm_le {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ ν : Measure X} (h : ν ≤ μ) (f : Lp F 2 μ) :
    ‖restrictLp h f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).mono_measure h).toLp f‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_mono_measure f h)

private def mulOpBound {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Q : Set E4} (hQ : IsCompact Q)
    (a : E4 → F →L[ℝ] G) (ha : Continuous a) : ℝ :=
  max 0 (Classical.choose (hQ.exists_bound_of_continuousOn ha.continuousOn))

private theorem mulOpLp_memLp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Q : Set E4} (hQ : IsCompact Q)
    (a : E4 → F →L[ℝ] G) (ha : Continuous a)
    (f : Lp F 2 ((volume : Measure E4).restrict Q)) :
    MemLp (fun x => a x (f x)) 2 ((volume : Measure E4).restrict Q) := by
  let μ := (volume : Measure E4).restrict Q
  let M := mulOpBound hQ a ha
  have hAE : ∀ᵐ x ∂μ, ‖a x‖ ≤ M :=
    (ae_restrict_mem hQ.isClosed.measurableSet).mono fun x hx =>
      (Classical.choose_spec (hQ.exists_bound_of_continuousOn ha.continuousOn) x hx).trans
        (le_max_right _ _)
  apply (Lp.memLp f).of_le_mul (c := M)
    ((continuous_fst.clm_apply continuous_snd :
        Continuous (fun p : (F →L[ℝ] G) × F => p.1 p.2)).comp_aestronglyMeasurable
      (ha.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f)))
  filter_upwards [hAE] with x hx
  exact ((a x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private def mulOpFun {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Q : Set E4} (hQ : IsCompact Q)
    (a : E4 → F →L[ℝ] G) (ha : Continuous a)
    (f : Lp F 2 ((volume : Measure E4).restrict Q)) :
    Lp G 2 ((volume : Measure E4).restrict Q) :=
  (mulOpLp_memLp hQ a ha f).toLp (fun x => a x (f x))

private def mulOpLp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Q : Set E4} (hQ : IsCompact Q)
    (a : E4 → F →L[ℝ] G) (ha : Continuous a) :
    Lp F 2 ((volume : Measure E4).restrict Q) →L[ℝ]
      Lp G 2 ((volume : Measure E4).restrict Q) := by
  let μ := (volume : Measure E4).restrict Q
  let M := mulOpBound hQ a ha
  have hM0 : 0 ≤ M := le_max_left _ _
  have hAE : ∀ᵐ x ∂μ, ‖a x‖ ≤ M :=
    (ae_restrict_mem hQ.isClosed.measurableSet).mono fun x hx =>
      (Classical.choose_spec (hQ.exists_bound_of_continuousOn ha.continuousOn) x hx).trans
        (le_max_right _ _)
  have hTo (f : Lp F 2 μ) : (mulOpFun hQ a ha f : E4 → G) =ᵐ[μ] fun x => a x (f x) :=
    (mulOpLp_memLp hQ a ha f).coeFn_toLp
  let L : Lp F 2 μ →ₗ[ℝ] Lp G 2 μ :=
    { toFun := mulOpFun hQ a ha
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hTo (f + g), hTo f, hTo g, Lp.coeFn_add (mulOpFun hQ a ha f) (mulOpFun hQ a ha g),
          Lp.coeFn_add f g] with x hfg hf hg hOut hIn
        change mulOpFun hQ a ha (f + g) x = (mulOpFun hQ a ha f + mulOpFun hQ a ha g) x
        rw [hfg, hIn, Pi.add_apply, map_add, ← hf, ← hg]
        exact hOut.symm
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [hTo (c • f), hTo f, Lp.coeFn_smul c (mulOpFun hQ a ha f),
          Lp.coeFn_smul c f] with x hcf hf hOut hIn
        change mulOpFun hQ a ha (c • f) x = (c • mulOpFun hQ a ha f) x
        rw [hcf, hIn, Pi.smul_apply, map_smul, ← hf]
        exact hOut.symm }
  exact L.mkContinuous M fun f => by
    have hPt : ∀ᵐ x ∂μ, ‖mulOpFun hQ a ha f x‖ ≤ M * ‖f x‖ := by
      filter_upwards [hTo f, hAE] with x hx hax
      rw [hx]
      exact ((a x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hax (norm_nonneg _))
    have hE := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable (mulOpFun hQ a ha f)) hPt 2
    have hFin : ENNReal.ofReal M * eLpNorm f 2 μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top
    change ‖mulOpFun hQ a ha f‖ ≤ M * ‖f‖
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hM0, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hFin hE

private theorem mulOpLp_coeFn {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Q : Set E4} (hQ : IsCompact Q)
    (a : E4 → F →L[ℝ] G) (ha : Continuous a)
    (f : Lp F 2 ((volume : Measure E4).restrict Q)) :
    (mulOpLp hQ a ha f : E4 → G) =ᵐ[(volume : Measure E4).restrict Q] fun x => a x (f x) :=
  (mulOpLp_memLp hQ a ha f).coeFn_toLp

private theorem coe_list_sum_lp {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E4} (s : List ι) (q : ι → Lp F 2 μ) (f : ι → E4 → F)
    (hf : ∀ a ∈ s, (q a : E4 → F) =ᵐ[μ] f a) :
    ((s.map q).sum : E4 → F) =ᵐ[μ] fun x => (s.map fun a => f a x).sum := by
  induction s with
  | nil => exact Lp.coeFn_zero F 2 μ
  | cons a s ih =>
    have h₁ := hf a List.mem_cons_self
    have h₂ := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons]
    filter_upwards [Lp.coeFn_add (q a) (s.map q).sum, h₁, h₂] with x hx hax hsx
    exact hx.trans (congrArg₂ (· + ·) hax hsx)

private theorem tendsto_list_sum {ι α H : Type*} [AddCommMonoid H] [TopologicalSpace H]
    [ContinuousAdd H] {l : Filter α} (s : List ι) (f : ι → α → H) (v : ι → H)
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (v a))) :
    Tendsto (fun n => (s.map (fun a => f a n)).sum) l (𝓝 (s.map v).sum) := by
  induction s with
  | nil => exact tendsto_const_nhds
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

private def conjIso {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) :
    (A ≃ₗᵢ[ℝ] A) ≃* (B ≃ₗᵢ[ℝ] B) where
  toFun g := (e.symm.trans g).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv g := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp

private def conjDeck {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) :
    ((E4 ≃ₗᵢ[ℝ] E4) × (A ≃ₗᵢ[ℝ] A)) ≃* ((E4 ≃ₗᵢ[ℝ] E4) × (B ≃ₗᵢ[ℝ] B)) :=
  (MulEquiv.refl _).prodCongr (conjIso e)

private def embedAdF : AdF ≃ₗᵢ[ℝ] ScalarCoord where
  toFun a := WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ Ad) 0 => a.ofLp i.2)
  invFun y := WithLp.toLp 2 (fun j : Fin (Module.finrank ℝ Ad) => y.ofLp (Fin.elim0, j))
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  left_inv a := by ext j; rfl
  right_inv y := by
    ext ⟨a, j⟩
    change y.ofLp (Fin.elim0, j) = y.ofLp (a, j)
    rw [Subsingleton.elim Fin.elim0 a]
  norm_map' a := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin 4)]
    · rfl
    · intro b _ hb; exact absurd (Subsingleton.elim b Fin.elim0) hb
    · intro h; exact absurd (Finset.mem_univ _) h

private def encodeLp (μ : Measure E4) : Lp AdF 2 μ →L[ℝ] Lp ScalarCoord 2 μ :=
  embedAdF.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ

private theorem encodeLp_coeFn (μ : Measure E4) (f : Lp AdF 2 μ) :
    (encodeLp μ f : E4 → ScalarCoord) =ᵐ[μ] fun x => embedAdF (f x) :=
  ContinuousLinearMap.coeFn_compLpL embedAdF.toLinearIsometry.toContinuousLinearMap f

private theorem clm_comp_contDiff {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) {f : E4 → A} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => L (f x)) :=
  L.contDiff.comp hf

set_option backward.isDefEq.respectTransparency false in
private theorem contDiff_coord_symm_embed (coord : Cf0 ≃L[ℝ] ScalarCoord)
    {f : E4 → AdF} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => coord.symm (embedAdF (f x))) := by
  have h1 : ContDiff ℝ ∞ (fun x => embedAdF (f x)) :=
    @clm_comp_contDiff AdF ScalarCoord inferInstance inferInstance inferInstance inferInstance
      embedAdF.toLinearIsometry.toContinuousLinearMap f hf
  exact @clm_comp_contDiff ScalarCoord Cf0 inferInstance inferInstance inferInstance inferInstance
    coord.symm.toContinuousLinearMap (fun x => embedAdF (f x)) h1

private theorem sum_fin_words_double_le (k : ℕ) (c : ℝ)
    (f : (j : Fin (k + 1)) → (Fin j.val → Fin 4) → ℝ) (hf : ∀ j a, f j a ≤ c) :
    (∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, f j a) ≤
      (∑ j : Fin (k + 1), (4 : ℝ) ^ j.val) * c := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    (∑ a : Fin j.val → Fin 4, f j a) ≤ ∑ _a : Fin j.val → Fin 4, c :=
      Finset.sum_le_sum fun a _ => hf j a
    _ = ((Fintype.card (Fin j.val → Fin 4) : ℕ) : ℝ) * c := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (4 : ℝ) ^ j.val * c := by simp

private theorem translate_measurePreserving_restrict (x₀ : E4) (S S₀ : Set E4)
    (hPre : (fun y : E4 => x₀ + y) ⁻¹' S = S₀) :
    MeasurePreserving (fun y : E4 => x₀ + y)
      ((volume : Measure E4).restrict S₀) ((volume : Measure E4).restrict S) := by
  let e : E4 ≃ₜ E4 := Homeomorph.addLeft x₀
  have hEmb : MeasurableEmbedding (e : E4 → E4) := e.toMeasurableEquiv.measurableEmbedding
  have hVol : Measure.map (e : E4 → E4) (volume : Measure E4) = volume :=
    (measurePreserving_add_left (volume : Measure E4) x₀).map_eq
  refine ⟨hEmb.measurable, ?_⟩
  subst hPre
  change Measure.map (e : E4 → E4) ((volume : Measure E4).restrict ((e : E4 → E4) ⁻¹' S)) = _
  rw [← hEmb.restrict_map, hVol]

private theorem isometry_measurePreserving_ball (x₀ : E4) (R : ℝ)
    (L : E4 ≃ₗᵢ[ℝ] E4) (hFix : L x₀ = x₀) :
    MeasurePreserving (L : E4 → E4)
      ((volume : Measure E4).restrict (Metric.ball x₀ R))
      ((volume : Measure E4).restrict (Metric.ball x₀ R)) := by
  have hPre : (L : E4 → E4) ⁻¹' Metric.ball x₀ R = Metric.ball x₀ R := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball]
    conv_lhs => rw [← hFix]
    rw [L.dist_map]
  have h := L.measurePreserving
  have he : MeasurableEmbedding (L : E4 → E4) := L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine ⟨h.measurable, ?_⟩
  calc
    Measure.map L ((volume : Measure E4).restrict (Metric.ball x₀ R))
        = (Measure.map L (volume : Measure E4)).restrict (Metric.ball x₀ R) := by
          rw [he.restrict_map, hPre]
    _ = (volume : Measure E4).restrict (Metric.ball x₀ R) :=
          congrArg (fun ν : Measure E4 => ν.restrict (Metric.ball x₀ R)) h.map_eq

private theorem translate_weak_jets (nF : ℕ) (x₀ : E4)
    {W W₀ : Set E4} (hW : IsOpen W) (hPre : (fun y : E4 => x₀ + y) ⁻¹' W = W₀) (k : ℕ) :
    let F := EuclideanSpace ℝ (Fin nF)
    let flat := (volume : Measure E4).restrict W
    let flat₀ := (volume : Measure E4).restrict W₀
    ∃ pull : Lp F 2 flat ≃L[ℝ] Lp F 2 flat₀,
      (∀ f, (pull f : E4 → F) =ᵐ[flat₀] fun y => f (x₀ + y)) ∧
      (∀ f, (pull.symm f : E4 → F) =ᵐ[flat] fun x => f (x - x₀)) ∧
      ∀ jets : Word → Lp F 2 flat,
        (∀ (word : Word) (i : Fin 4), word.length < k →
          ∀ v : E4 → F, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W →
            (∫ x : E4, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
              -(∫ x : E4, inner ℝ (jets word x) (dirDeriv i v x) ∂flat)) →
        (∀ (word : Word) (i : Fin 4), word.length < k →
          ∀ v : E4 → F, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W₀ →
            (∫ y : E4, inner ℝ (pull (jets (i :: word)) y) (v y) ∂flat₀) =
              -(∫ y : E4, inner ℝ (pull (jets word) y) (dirDeriv i v y) ∂flat₀)) := by
  subst hPre
  let LId : E4 ≃L[ℝ] E4 := ContinuousLinearEquiv.refl ℝ E4
  have hJac : 0 < |LinearMap.det LId.toLinearEquiv.toLinearMap| := by
    change 0 < |LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4)|
    simp
  have hVol : Measure.map (fun y : E4 => x₀ + LId y) (volume : Measure E4) =
      ENNReal.ofReal (|LinearMap.det LId.toLinearEquiv.toLinearMap|⁻¹) • (volume : Measure E4) := by
    have hDet : |LinearMap.det LId.toLinearEquiv.toLinearMap| = 1 := by
      change |LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4)| = 1
      simp
    rw [hDet, inv_one, ENNReal.ofReal_one, one_smul]
    exact (measurePreserving_add_left (volume : Measure E4) x₀).map_eq
  have hB1424 :=
    OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets.the_same_affine_pullback_transports_the_whole_finite_ordered_weak_jet_in_both_directions
      nF x₀ LId hJac hVol W hW
  obtain ⟨pull, hPullAE, hPullBackAE, _, _, _, _, hOrder⟩ := hB1424
  obtain ⟨_, _, hWeakFwd, _, _, _⟩ := hOrder k
  refine ⟨pull, hPullAE, hPullBackAE, fun jets hWeak => ?_⟩
  have hJId (word : Word) :
      (∑ a : Fin word.length → Fin 4,
        (∏ j : Fin word.length, (LId (basisDir (word.get j))).ofLp (a j)) •
          pull (jets (List.ofFn a))) = pull (jets word) := by
    rw [Finset.sum_eq_single word.get]
    · have hOne : (∏ j : Fin word.length, (LId (basisDir (word.get j))).ofLp (word.get j)) = 1 :=
        Finset.prod_eq_one fun j _ => by simp [LId, basisDir]
      rw [hOne, one_smul, List.ofFn_get]
    · intro a _ hNe
      have hEx : ∃ j : Fin word.length, a j ≠ word.get j := by
        by_contra hAll
        push Not at hAll
        exact hNe (funext hAll)
      obtain ⟨j, hj⟩ := hEx
      have hEntry : (LId (basisDir (word.get j))).ofLp (a j) = 0 := by
        change (EuclideanSpace.single (word.get j) (1 : ℝ)).ofLp (a j) = 0
        rw [PiLp.single_apply]
        split_ifs with h
        · exact absurd h hj
        · rfl
      have hZero : (∏ l : Fin word.length, (LId (basisDir (word.get l))).ofLp (a l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hEntry
      rw [hZero, zero_smul]
    · intro hAbs; exact False.elim (hAbs (Finset.mem_univ _))
  intro word i hw v hv
  have hRaw := (hWeakFwd jets).mp hWeak word i hw v hv
  dsimp only at hRaw
  rw [hJId (i :: word), hJId word] at hRaw
  exact hRaw

private theorem translate_deck_core_and_cutoff
    (nF : ℕ)
    (GammaF : Subgroup ((E4 ≃ₗᵢ[ℝ] E4) × (EuclideanSpace ℝ (Fin nF) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin nF))))
    [Fintype GammaF]
    (U : Set E4) (hU : IsOpen U) (x₀ : E4) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hx₀Fix : ∀ g : GammaF, g.val.1 x₀ = x₀)
    (hClosedU : Metric.closedBall x₀ R ⊆ U)
    (hClosedBox : Metric.closedBall (0 : E4) R ⊆ {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi})
    (ρ : E4 → ℝ) (hρSmooth : ContDiff ℝ ∞ ρ) (hρPos : ∀ x, 0 < ρ x)
    (hρDeck : ∀ (g : GammaF) (x : E4), ρ (g.val.1 x) = ρ x)
    (χ : E4 → ℝ) (hχSmooth : ContDiff ℝ ∞ χ) (hχSupp : tsupport χ ⊆ Metric.closedBall x₀ r)
    (hχDeck : ∀ (g : GammaF) (x : E4), χ (g.val.1 x) = χ x)
    (k : ℕ) :
    let F := EuclideanSpace ℝ (Fin nF)
    let W := Metric.ball x₀ R
    let Q := Metric.closedBall x₀ r
    let flat := (volume : Measure E4).restrict W
    let mQ := (volume : Measure E4).restrict Q
    let actF := fun (g : GammaF) (f : E4 → F) (x : E4) => g.val.2 (f (g.val.1.symm x))
    ∃ D > (0 : ℝ),
      ∀ jets : Word → Lp F 2 flat,
        (∀ g : GammaF, actF g (fun x : E4 => jets [] x) =ᵐ[flat] fun x => jets [] x) →
        (∀ (word : Word) (i : Fin 4), word.length < k →
          ∀ v : E4 → F, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W →
            (∫ x : E4, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
              -(∫ x : E4, inner ℝ (jets word x) (dirDeriv i v x) ∂flat)) →
        ∃ (vχ : ℕ → E4 → F) (jetsQ : Word → Lp F 2 mQ) (approxQ : Word → ℕ → Lp F 2 mQ),
          (∀ n, ContDiff ℝ ∞ (vχ n) ∧ tsupport (vχ n) ⊆ Q ∧ ∀ g : GammaF, actF g (vχ n) = vχ n) ∧
          (∀ word, word.length ≤ k →
            (∀ n, (fun x : E4 => approxQ word n x) =ᵐ[mQ] wordDeriv word (vχ n)) ∧
            Tendsto (approxQ word) atTop (𝓝 (jetsQ word))) ∧
          ((fun x : E4 => jetsQ [] x) =ᵐ[mQ] fun x => χ x • jets [] x) ∧
          ∀ (m : ℕ) (i : Fin m → Fin 4), m ≤ k →
            ‖jetsQ (List.ofFn i)‖ ≤
              D * ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖ := by
  classical
  intro F W Q flat mQ actF
  have hR : 0 < R := hr.trans hrR
  have hQCompact : IsCompact Q := isCompact_closedBall x₀ r
  have hQW : Q ⊆ W := Metric.closedBall_subset_ball hrR
  have hMQLe : mQ ≤ flat := Measure.restrict_mono hQW le_rfl
  let R_Q : Lp F 2 flat →L[ℝ] Lp F 2 mQ := restrictLp hMQLe
  let Mχ : E4 → F →L[ℝ] F := fun x => χ x • ContinuousLinearMap.id ℝ F
  have hMχSmooth : ContDiff ℝ ∞ Mχ := hχSmooth.smul contDiff_const
  obtain ⟨D_mul, hDmulPos, hMul⟩ :=
    OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets.the_same_smooth_matrix_coefficients_multiply_all_the_original_ordered_L2_weak_jets
      nF nF U x₀ R hU hR hClosedU Mχ hMχSmooth.contDiffOn k
  let W₀ := Metric.ball (0 : E4) R
  let Q₀ := Metric.closedBall (0 : E4) r
  let flat₀ := (volume : Measure E4).restrict W₀
  have hPreW : (fun y : E4 => x₀ + y) ⁻¹' W = W₀ := by
    ext y; simp [W, W₀, Metric.mem_ball, dist_eq_norm]
  obtain ⟨pull, hPullAE, hPullBackAE, hPullWeak⟩ :=
    translate_weak_jets nF x₀ Metric.isOpen_ball hPreW k
  let ρ₀ : E4 → ℝ := fun y => ρ (x₀ + y)
  have hρ₀Cont : ContinuousOn ρ₀ (Metric.closedBall (0 : E4) R) :=
    (hρSmooth.continuous.comp (continuous_const.add continuous_id)).continuousOn
  have hρ₀Pos : ∀ y ∈ Metric.closedBall (0 : E4) R, 0 < ρ₀ y := fun y _ => hρPos (x₀ + y)
  have hρ₀Deck : ∀ (g : GammaF), ∀ y ∈ W₀, ρ₀ (g.val.1 y) = ρ₀ y := fun g y _ => by
    dsimp only [ρ₀]
    have hEq : x₀ + g.val.1 y = g.val.1 (x₀ + y) := by rw [map_add, hx₀Fix g]
    rw [hEq]
    exact hρDeck g (x₀ + y)
  have hQ₀Map : ∀ g : GammaF, MapsTo (g.val.1 : E4 → E4) Q₀ Q₀ := fun g y hy => by
    simpa only [Q₀, Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
  have hAGY56 :=
    (OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores.the_same_full_axis_weak_jets_have_one_equivariant_compact_smooth_core_in_both_measures
      nF GammaF R hR hClosedBox Q₀ (isCompact_closedBall 0 r) (Metric.closedBall_subset_ball hrR)
      hQ₀Map ρ₀ hρ₀Cont hρ₀Pos hρ₀Deck).2
  have hMPW : MeasurePreserving (fun y : E4 => x₀ + y) flat₀ flat :=
    translate_measurePreserving_restrict x₀ W W₀ hPreW
  have hMPQBack : MeasurePreserving (fun x : E4 => x - x₀) mQ ((volume : Measure E4).restrict Q₀) := by
    have hPreBack : (fun x : E4 => x - x₀) ⁻¹' Q₀ = Q := by
      ext x; simp [Q₀, Q, Metric.mem_closedBall, dist_eq_norm]
    have hEmb : MeasurableEmbedding (fun x : E4 => x - x₀) :=
      (Homeomorph.subRight x₀).toMeasurableEquiv.measurableEmbedding
    refine ⟨hEmb.measurable, ?_⟩
    change Measure.map (fun x : E4 => x - x₀) ((volume : Measure E4).restrict Q) =
      (volume : Measure E4).restrict Q₀
    rw [← hPreBack, ← hEmb.restrict_map, (measurePreserving_sub_right (volume : Measure E4) x₀).map_eq]
  have hMPWBack : MeasurePreserving (fun x : E4 => x - x₀) flat flat₀ := by
    have hPreBack : (fun x : E4 => x - x₀) ⁻¹' W₀ = W := by
      ext x; simp [W₀, W, Metric.mem_ball, dist_eq_norm]
    have hEmb : MeasurableEmbedding (fun x : E4 => x - x₀) :=
      (Homeomorph.subRight x₀).toMeasurableEquiv.measurableEmbedding
    refine ⟨hEmb.measurable, ?_⟩
    change Measure.map (fun x : E4 => x - x₀) ((volume : Measure E4).restrict W) =
      (volume : Measure E4).restrict W₀
    rw [← hPreBack, ← hEmb.restrict_map, (measurePreserving_sub_right (volume : Measure E4) x₀).map_eq]
  refine ⟨D_mul, hDmulPos, ?_⟩
  intro jets hInv0 hWeak
  obtain ⟨outJets, _, hOutRead, hOutBound⟩ := hMul jets hWeak
  let jets₀ : Word → Lp F 2 flat₀ := fun w => pull (jets w)
  have hJets₀Weak := hPullWeak jets hWeak
  have hJets₀Inv (g : GammaF) : actF g (fun y : E4 => jets₀ [] y) =ᵐ[flat₀] fun y => jets₀ [] y := by
    have hGPres : MeasurePreserving (g.val.1.symm : E4 → E4) flat₀ flat₀ :=
      isometry_measurePreserving_ball 0 R g.val.1.symm (map_zero _)
    have h1 : (fun y => jets₀ [] (g.val.1.symm y)) =ᵐ[flat₀] fun y => jets [] (x₀ + g.val.1.symm y) :=
      hGPres.quasiMeasurePreserving.ae_eq_comp (hPullAE (jets []))
    have h2 : actF g (fun x => jets [] x) ∘ (fun y => x₀ + y) =ᵐ[flat₀]
        (fun x => jets [] x) ∘ (fun y => x₀ + y) :=
      hMPW.quasiMeasurePreserving.ae_eq_comp (hInv0 g)
    have hFixSymm : g.val.1.symm x₀ = x₀ := by
      have h := congrArg g.val.1.symm (hx₀Fix g)
      simpa only [LinearIsometryEquiv.symm_apply_apply] using h.symm
    filter_upwards [h1, h2, hPullAE (jets [])] with y hy1 hy2 hy3
    change g.val.2 (jets₀ [] (g.val.1.symm y)) = jets₀ [] y
    rw [hy1]
    have hComm : x₀ + g.val.1.symm y = g.val.1.symm (x₀ + y) := by rw [map_add, hFixSymm]
    rw [hComm]
    exact hy2.trans hy3.symm
  obtain ⟨_, _, v₀, localJets₀, approx₀, _, _, _, _, _, _, hv₀Props, hAGY56Words⟩ :=
    hAGY56 k jets₀ hJets₀Inv hJets₀Weak
  let v (n : ℕ) : E4 → F := fun x => v₀ n (x - x₀)
  let vχ (n : ℕ) : E4 → F := fun x => χ x • v n x
  have hvSmooth (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    (hv₀Props n).1.comp (contDiff_id.sub contDiff_const)
  have hvχProps (n : ℕ) :
      ContDiff ℝ ∞ (vχ n) ∧ tsupport (vχ n) ⊆ Q ∧ ∀ g : GammaF, actF g (vχ n) = vχ n := by
    refine ⟨hχSmooth.smul (hvSmooth n), (tsupport_smul_subset_left χ (v n)).trans hχSupp, ?_⟩
    intro g
    funext x
    have hFixSymm : g.val.1.symm x₀ = x₀ := by
      have h := congrArg g.val.1.symm (hx₀Fix g)
      simpa only [LinearIsometryEquiv.symm_apply_apply] using h.symm
    have hχSymm : χ (g.val.1.symm x) = χ x := by
      have h := hχDeck g (g.val.1.symm x)
      simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm
    change g.val.2 (χ (g.val.1.symm x) • v₀ n (g.val.1.symm x - x₀)) = χ x • v₀ n (x - x₀)
    rw [hχSymm, map_smul]
    congr 1
    have hSub : g.val.1.symm x - x₀ = g.val.1.symm (x - x₀) := by rw [map_sub, hFixSymm]
    rw [hSub]
    exact congrFun ((hv₀Props n).2.2.2 g) (x - x₀)
  let localJets (w : Word) : Lp F 2 flat := pull.symm (localJets₀ w)
  let approxW (w : Word) (n : ℕ) : Lp F 2 flat := pull.symm (approx₀ w n)
  have hLocalQ (w : Word) (hw : w.length ≤ k) : R_Q (localJets w) = R_Q (jets w) := by
    apply Lp.ext
    have hOnQ₀ : (localJets₀ w : E4 → F) =ᵐ[(volume : Measure E4).restrict Q₀] jets₀ w :=
      (hAGY56Words w hw).1
    have hPullBack0 : (fun x : E4 => localJets₀ w (x - x₀)) =ᵐ[mQ] fun x => jets₀ w (x - x₀) :=
      hMPQBack.quasiMeasurePreserving.ae_eq_comp hOnQ₀
    have hPull0Q : (jets₀ w : E4 → F) =ᵐ[(volume : Measure E4).restrict Q₀] fun y => jets w (x₀ + y) :=
      ae_mono (Measure.restrict_mono (Metric.closedBall_subset_ball hrR) le_rfl) (hPullAE (jets w))
    have hPullBack1 : (fun x : E4 => jets₀ w (x - x₀)) =ᵐ[mQ] fun x => jets w x := by
      filter_upwards [hMPQBack.quasiMeasurePreserving.ae_eq_comp hPull0Q] with x hx
      simpa only [Function.comp_apply, add_sub_cancel] using hx
    filter_upwards [restrictLp_coeFn hMQLe (localJets w), restrictLp_coeFn hMQLe (jets w),
      ae_mono hMQLe (hPullBackAE (localJets₀ w)), hPullBack0, hPullBack1] with x h1 h2 h3 h4 h5
    exact h1.trans (h3.trans (h4.trans (h5.trans h2.symm)))
  have hApproxWAE (w : Word) (hw : w.length ≤ k) (n : ℕ) :
      (approxW w n : E4 → F) =ᵐ[flat] wordDeriv w (v n) := by
    have h0 : (approx₀ w n : E4 → F) =ᵐ[flat₀] wordDeriv w (v₀ n) := (hAGY56Words w hw).2.2.1 n
    have h1 := hMPWBack.quasiMeasurePreserving.ae_eq_comp h0
    filter_upwards [hPullBackAE (approx₀ w n), h1] with x hx1 hx2
    exact hx1.trans (hx2.trans (congrFun (wordDeriv_translate_sub x₀ (hv₀Props n).1 w).symm x))
  have hApproxWLim (w : Word) (hw : w.length ≤ k) :
      Tendsto (approxW w) atTop (𝓝 (localJets w)) :=
    (pull.symm.continuous.tendsto _).comp (hAGY56Words w hw).2.2.2.1
  let mulP (p : Word × Word) : Lp F 2 mQ →L[ℝ] Lp F 2 mQ :=
    mulOpLp hQCompact (wordDeriv p.1 Mχ) (wordDeriv_smooth hMχSmooth p.1).continuous
  let leibniz (w : Word) (J : Word → Lp F 2 mQ) : Lp F 2 mQ :=
    ((orderedSplits w).map fun p => mulP p (J p.2)).sum
  let jetsQ (w : Word) : Lp F 2 mQ := R_Q (outJets w)
  let approxQ (w : Word) (n : ℕ) : Lp F 2 mQ := leibniz w (fun u => R_Q (approxW u n))
  have hLeibnizEqOut (w : Word) (hw : w.length ≤ k) :
      leibniz w (fun u => R_Q (jets u)) = jetsQ w := by
    apply Lp.ext
    have hEach (p : Word × Word) (_ : p ∈ orderedSplits w) :
        (mulP p (R_Q (jets p.2)) : E4 → F) =ᵐ[mQ] fun x => wordDeriv p.1 Mχ x (jets p.2 x) := by
      filter_upwards [mulOpLp_coeFn hQCompact (wordDeriv p.1 Mχ)
          (wordDeriv_smooth hMχSmooth p.1).continuous (R_Q (jets p.2)),
        restrictLp_coeFn hMQLe (jets p.2)] with x h1 h2
      rw [h1, h2]
    have hSum := coe_list_sum_lp (orderedSplits w) (fun p => mulP p (R_Q (jets p.2)))
      (fun p x => wordDeriv p.1 Mχ x (jets p.2 x)) hEach
    have hOutQ : (jetsQ w : E4 → F) =ᵐ[mQ]
        fun x => ((orderedSplits w).map fun p => wordDeriv p.1 Mχ x (jets p.2 x)).sum :=
      (restrictLp_coeFn hMQLe (outJets w)).trans (ae_mono hMQLe (hOutRead w hw))
    exact hSum.trans hOutQ.symm
  refine ⟨vχ, jetsQ, approxQ, hvχProps, ?_, ?_, ?_⟩
  · intro word hw
    refine ⟨fun n => ?_, ?_⟩
    · have hEach (p : Word × Word) (hp : p ∈ orderedSplits word) :
          (mulP p (R_Q (approxW p.2 n)) : E4 → F) =ᵐ[mQ]
            fun x => wordDeriv p.1 Mχ x (wordDeriv p.2 (v n) x) := by
        have hpLen : p.2.length ≤ k := (orderedSplits_lengths word p hp).2.trans hw
        filter_upwards [mulOpLp_coeFn hQCompact (wordDeriv p.1 Mχ)
            (wordDeriv_smooth hMχSmooth p.1).continuous (R_Q (approxW p.2 n)),
          restrictLp_coeFn hMQLe (approxW p.2 n),
          ae_mono hMQLe (hApproxWAE p.2 hpLen n)] with x h1 h2 h3
        rw [h1, h2, h3]
      refine (coe_list_sum_lp (orderedSplits word) (fun p => mulP p (R_Q (approxW p.2 n)))
        (fun p x => wordDeriv p.1 Mχ x (wordDeriv p.2 (v n) x)) hEach).trans ?_
      exact Eventually.of_forall fun x => (wordDeriv_clm_apply_leibniz Mχ hMχSmooth (v n) (hvSmooth n) word x).symm
    · have hLimLocal : Tendsto (approxQ word) atTop (𝓝 (leibniz word fun u => R_Q (localJets u))) := by
        refine tendsto_list_sum (orderedSplits word)
          (fun p n => mulP p (R_Q (approxW p.2 n)))
          (fun p => mulP p (R_Q (localJets p.2))) fun p hp => ?_
        have hpLen : p.2.length ≤ k := (orderedSplits_lengths word p hp).2.trans hw
        exact ((mulP p).continuous.tendsto _).comp
          ((R_Q.continuous.tendsto _).comp (hApproxWLim p.2 hpLen))
      have hEqLim : leibniz word (fun u => R_Q (localJets u)) = jetsQ word := by
        have hEqArgs : ((orderedSplits word).map fun p => mulP p (R_Q (localJets p.2))) =
            ((orderedSplits word).map fun p => mulP p (R_Q (jets p.2))) := by
          apply List.map_congr_left
          intro p hp
          rw [hLocalQ p.2 ((orderedSplits_lengths word p hp).2.trans hw)]
        change ((orderedSplits word).map fun p => mulP p (R_Q (localJets p.2))).sum = jetsQ word
        rw [hEqArgs]
        exact hLeibnizEqOut word hw
      rwa [hEqLim] at hLimLocal
  · have h0 := (restrictLp_coeFn hMQLe (outJets [])).trans
      (ae_mono hMQLe (hOutRead [] (Nat.zero_le k)))
    filter_upwards [h0] with x hx
    change (R_Q (outJets []) : E4 → F) x = χ x • jets [] x
    exact hx.trans (by
      change (χ x • ContinuousLinearMap.id ℝ F) (jets [] x) + 0 = χ x • jets [] x
      rw [add_zero]
      rfl)
  · intro m i hm
    exact (restrictLp_norm_le hMQLe (outJets (List.ofFn i))).trans (hOutBound m i hm)

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_compact_equivariant_scalar_solution_returns_its_actual_native_higher_patch :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  0 < ν →
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let phi := ASDGeometry.uniformizingMap G ν C.chart;
    let V := Model 4;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
    let nF := Module.finrank ℝ ad;
    let F := EuclideanSpace ℝ (Fin nF);
    let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
    let vol := (volume : Measure V);
    let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    let native0 := fun (T : Tensor) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (T q);
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
      let act := fun (h : Gamma) (f : V → ad) (x : V) => h.val.2 (f (h.val.1.symm x));
      let isDeck := fun (h : Gamma) (j : ℤ) =>
        (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
        (∀ v : ad, h.val.2 v = C.isotropy j v);
      (∀ h : Gamma, ∃ j : ℤ, isDeck h j) → (∀ j : ℤ, ∃ h : Gamma, isDeck h j) →
      ∀ (q₀ : P) (k : ℕ) (x₀ : V) (R r : ℝ), 0 < r → r < R →
        (∀ h : Gamma, h.val.1 x₀ = x₀) →
        let ec := originalComplementAdaptedChart G C.chart q₀;
        Metric.closedBall x₀ R ⊆ U → Metric.closedBall (0 : V) R ⊆ box →
        (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
        let W := Metric.ball x₀ R;
        let Q := Metric.closedBall x₀ r;
        let Phys := {q : P | q.val ∈ phi '' Q};
        Phys ⊆ ec.target → (∀ z : Off, pc z ∈ Phys ↔ z.val ∈ Q) →
        let flat := vol.restrict W;
        let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
        let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
          (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
        let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
        let Jet := ASDDomains.JetSpace μ 0 k;
        let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
        let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
        ∀ (β : P → ℝ) (χ : V → ℝ),
          Measurable β → (∀ q, 0 ≤ β q ∧ β q ≤ 1) → (∀ q ∉ Phys, β q = 0) →
          ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
          (∀ h : Gamma, ∀ x : V, χ (h.val.1 x) = χ x) →
          (∀ z : Off, χ z.val = β (pc z)) →
          ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
            ∃ D > (0 : ℝ),
              ∀ (u : Lp ad 2 phys) (T : Tensor),
                (∀ h : Gamma, act h (fun x : V => u x) =ᵐ[phys] (fun x : V => u x)) →
                MemLp (native0 T) 2 μ →
                (fun z : Off => u z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z (T (pc z) 0)) →
                ∀ jets : List (Fin 4) → Lp F 2 flat,
                  (fun x : V => jets [] x) =ᵐ[flat] (fun x => e (u x)) →
                  (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                    ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                      (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                        -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat)) →
                  ∃ (x : X) (core : ℕ → Core),
                    Tendsto (fun j => coreJet (core j)) atTop (𝓝 x.val) ∧
                    ‖x‖ ≤ D * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖ ∧
                    (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q ∉ Phys → x.val.ofLp j q = 0) ∧
                    (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] native0 (fun q => β q • T q) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref b ad μ hν hGeom Adj Tan AdjMap TanMap hAdj hTan s
    C U phi V Off pc nF F e dir δ vol box ρ Tensor native0
    Gamma iGamma act isDeck hFromDeck hToDeck q₀ k x₀ R r hr hrR hx₀Fix
    ec hClosedU hClosedBox hEc W Q Phys hPhysEc hPhysOff flat phys mZ
    Core Jet Native coreJet β χ hβMeas hβ01 hβZero hχSmooth hχSupp hχDeck hχOff X hX
  letI : Fintype Gamma := iGamma
  have hUOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hWOpen : IsOpen W := Metric.isOpen_ball
  have hWClosureSub : closure W ⊆ Metric.closedBall x₀ R := Metric.closure_ball_subset_closedBall
  have hWCompact : IsCompact (closure W) :=
    (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure hWClosureSub
  have hWClosureU : closure W ⊆ U := hWClosureSub.trans hClosedU
  have hWEc : ∀ z : Off, z.val ∈ closure W → pc z ∈ ec.target :=
    fun z hz => hEc z (hWClosureSub hz)
  have hQCompact : IsCompact Q := isCompact_closedBall x₀ r
  have hQW : Q ⊆ W := Metric.closedBall_subset_ball hrR
  have hQU : Q ⊆ U := hQW.trans (subset_closure.trans hWClosureU)
  let mQ : Measure V := vol.restrict Q
  have hMQLe : mQ ≤ flat := Measure.restrict_mono hQW le_rfl
  let mOff : Measure Off := Measure.comap (Subtype.val : Off → V) mQ
  have hB1281 :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  have hρSmooth : ContDiff ℝ ∞ ρ := hB1281.1
  have hρPos : ∀ x, 0 < ρ x := hB1281.2.1
  have hρDeckZ : ∀ (j : ℤ) (x : V), ρ (ASDAdjoint.deckCoordinates ν j x) = ρ x := hB1281.2.2.1
  let GammaF : Subgroup ((V ≃ₗᵢ[ℝ] V) × (F ≃ₗᵢ[ℝ] F)) := Gamma.map (conjDeck e).toMonoidHom
  let eGamma : Gamma ≃ GammaF :=
    Subgroup.equivMapOfInjective Gamma (conjDeck e).toMonoidHom (conjDeck e).injective
  letI : Fintype GammaF := Fintype.ofEquiv Gamma eGamma
  have hx₀FixF (h : GammaF) : h.val.1 x₀ = x₀ := by
    obtain ⟨g₀, rfl⟩ := eGamma.surjective h
    exact hx₀Fix g₀
  have hρDeckF (h : GammaF) (x : V) : ρ (h.val.1 x) = ρ x := by
    obtain ⟨g₀, rfl⟩ := eGamma.surjective h
    obtain ⟨j, hj, _⟩ := hFromDeck g₀
    change ρ (g₀.val.1 x) = ρ x
    rw [hj x]
    exact hρDeckZ j x
  have hχDeckF (h : GammaF) (x : V) : χ (h.val.1 x) = χ x := by
    obtain ⟨g₀, rfl⟩ := eGamma.surjective h
    exact hχDeck g₀ x
  have hEucAll :=
    translate_deck_core_and_cutoff nF GammaF U hUOpen x₀ R r hr hrR hx₀FixF hClosedU hClosedBox
      ρ hρSmooth hρPos hρDeckF χ hχSmooth hχSupp hχDeckF k
  let D_euc : ℝ := hEucAll.choose
  have hDeucPos : 0 < D_euc := hEucAll.choose_spec.1
  have hCoreEuc := hEucAll.choose_spec.2
  have hB1437 :=
    OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet.the_same_compact_equivariant_all_order_approximations_return_the_actual_closed_native_scalar_jet
      S hν hGeom hAdj hTan s q₀ k W hWOpen hWCompact hWClosureU hWEc
      Q hQCompact hQW hPhysEc hPhysOff
  let coord : Cf0 ≃L[ℝ] ScalarCoord := hB1437.choose
  have hCoordSpec : ∀ (v : Cf0) (i : TensorHSReadout.Index 4 nF 0),
      (coord v).ofLp i = e (v (fun j => basisDir (i.1 j))) i.2 := hB1437.choose_spec.1
  have hCoordSymmEmbed (a : AdF) (v : Fin 0 → V) :
      (coord.symm (embedAdF a)) v = e.symm a := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext j
    have hEq := hCoordSpec (coord.symm (embedAdF a)) (Fin.elim0, j)
    rw [coord.apply_symm_apply] at hEq
    have hv : v = fun l : Fin 0 => basisDir (Fin.elim0 l) := Subsingleton.elim _ _
    rw [hv]
    exact hEq.symm
  have hB1437s := hB1437.choose_spec.2
  let D_1437 : ℝ := hB1437s.choose
  have hD1437Pos : 0 < D_1437 := hB1437s.choose_spec.1
  have hB1437X := hB1437s.choose_spec.2 X hX
  have hB1437Return := hB1437X.choose_spec.2
  let K_lp : Lp AdF 2 mQ →L[ℝ] Lp ScalarCoord 2 mQ := encodeLp mQ
  let C_κ : ℝ := ‖K_lp‖ + 1
  have hCκPos : 0 < C_κ := add_pos_of_nonneg_of_pos (norm_nonneg K_lp) zero_lt_one
  let N_k : ℝ := ∑ j : Fin (k + 1), (4 : ℝ) ^ j.val
  have hNkPos : 0 < N_k := by
    have h0 : (4 : ℝ) ^ (0 : Fin (k + 1)).val ≤ N_k :=
      Finset.single_le_sum (f := fun j : Fin (k + 1) => (4 : ℝ) ^ j.val)
        (fun j _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) j.val) (Finset.mem_univ 0)
    have h1 : (0 : ℝ) < (4 : ℝ) ^ (0 : Fin (k + 1)).val := by norm_num
    exact h1.trans_le h0
  let D : ℝ := D_1437 * N_k * C_κ * D_euc
  have hDPos : 0 < D := mul_pos (mul_pos (mul_pos hD1437Pos hNkPos) hCκPos) hDeucPos
  have hFlatACPhys : flat ≪ phys := by
    apply withDensity_absolutelyContinuous'
      (hρSmooth.continuous.measurable.ennreal_ofReal.aemeasurable)
    exact Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hρPos x)).ne'
  have hOffOpen : IsOpen Off := original_off_axis_source_isOpen G ν C.chart
  have hInc : MeasurableEmbedding (Subtype.val : Off → V) :=
    MeasurableEmbedding.subtype_coe hOffOpen.measurableSet
  have hMOffACMZ : mOff ≪ mZ := by
    have h1 : mOff = (vol.comap (Subtype.val : Off → V)).restrict ((Subtype.val : Off → V) ⁻¹' Q) :=
      hInc.comap_restrict vol Q
    have h2 : mOff ≤ (vol.comap (Subtype.val : Off → V)).restrict ((Subtype.val : Off → V) ⁻¹' W) := by
      rw [h1]
      exact Measure.restrict_mono (preimage_mono hQW) le_rfl
    have h3 : mZ = ((vol.comap (Subtype.val : Off → V)).restrict ((Subtype.val : Off → V) ⁻¹' W)).withDensity
        (fun z => ENNReal.ofReal (ρ z.val)) :=
      restrict_withDensity (hInc.measurable hWOpen.measurableSet) (fun z => ENNReal.ofReal (ρ z.val))
    have h4 : (vol.comap (Subtype.val : Off → V)).restrict ((Subtype.val : Off → V) ⁻¹' W) ≪ mZ := by
      rw [h3]
      apply withDensity_absolutelyContinuous'
        ((hρSmooth.continuous.measurable.comp hInc.measurable).ennreal_ofReal.aemeasurable)
      exact Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hρPos z.val)).ne'
    exact (Measure.absolutelyContinuous_of_le h2).trans h4
  have hPhiCont : ContinuousOn phi U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      fun _ hx' => hx'
  have hPhysClosed : IsClosed Phys :=
    (hQCompact.image_of_continuousOn (hPhiCont.mono hQU)).isClosed.preimage continuous_subtype_val
  have hPhysMeas : MeasurableSet Phys := hPhysClosed.measurableSet
  refine ⟨D, hDPos, ?_⟩
  intro u T huDeck hTMem huRead jets hJets0 hJetsW
  have hJetsInvF (h : GammaF) :
      (fun x : V => h.val.2 (jets [] (h.val.1.symm x))) =ᵐ[flat] fun x => jets [] x := by
    obtain ⟨g₀, rfl⟩ := eGamma.surjective h
    have hMP : MeasurePreserving (g₀.val.1.symm : V → V) flat flat := by
      have hFixSymm : g₀.val.1.symm x₀ = x₀ := by
        have hh := congrArg g₀.val.1.symm (hx₀Fix g₀)
        simpa only [LinearIsometryEquiv.symm_apply_apply] using hh.symm
      exact isometry_measurePreserving_ball x₀ R g₀.val.1.symm hFixSymm
    have h1 := hMP.quasiMeasurePreserving.ae_eq_comp hJets0
    have h2 := hFlatACPhys.ae_eq (huDeck g₀)
    filter_upwards [h1, h2, hJets0] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx1
    change e (g₀.val.2 (e.symm (jets [] (g₀.val.1.symm x)))) = jets [] x
    rw [hx1, e.symm_apply_apply]
    exact (congrArg e hx2).trans hx3.symm
  have hJetsW' : ∀ (word : Word) (i : Fin 4), word.length < k →
      ∀ v : V → F, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W →
        (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
          -(∫ x : V, inner ℝ (jets word x) (dirDeriv i v x) ∂flat) :=
    fun word i hw v hv => hJetsW word i hw v hv.1 hv.2.1 hv.2.2
  have hEucInst := hCoreEuc jets hJetsInvF hJetsW'
  let vχ := hEucInst.choose
  have hEuc1 := hEucInst.choose_spec
  let jetsQ₀ := hEuc1.choose
  have hEuc2 := hEuc1.choose_spec
  let approxQ₀ := hEuc2.choose
  have hEuc3 := hEuc2.choose_spec
  have hvχProps := hEuc3.1
  have hApproxQ₀ := hEuc3.2.1
  have hJetsQ₀Zero := hEuc3.2.2.1
  have hJetsQ₀Bound := hEuc3.2.2.2
  let θ (n : ℕ) : V → Cf0 := fun x => coord.symm (embedAdF (vχ n x))
  let jetsQ (w : Word) : Lp ScalarCoord 2 mQ := K_lp (jetsQ₀ w)
  let approxQ (w : Word) (n : ℕ) : Lp ScalarCoord 2 mQ := K_lp (approxQ₀ w n)
  have hθProps (n : ℕ) :
      ContDiff ℝ ∞ (θ n) ∧ tsupport (θ n) ⊆ Q ∧
      ∀ (j : ℤ) (z : V) (v : Fin 0 → V),
        θ n (ASDAdjoint.deckCoordinates ν j z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v i)) =
        C.isotropy j (θ n z v) := by
    refine ⟨contDiff_coord_symm_embed coord (hvχProps n).1, ?_, ?_⟩
    · have hMapZero : coord.symm (embedAdF 0) = 0 := by rw [map_zero, map_zero]
      exact (tsupport_comp_subset (g := fun a : AdF => coord.symm (embedAdF a)) hMapZero (vχ n)).trans
        (hvχProps n).2.1
    · intro j z v
      obtain ⟨g₀, hg₁, hg₂⟩ := hToDeck j
      have hAct := congrFun ((hvχProps n).2.2 (eGamma g₀)) (g₀.val.1 z)
      change e (g₀.val.2 (e.symm (vχ n (g₀.val.1.symm (g₀.val.1 z))))) = vχ n (g₀.val.1 z) at hAct
      rw [LinearIsometryEquiv.symm_apply_apply] at hAct
      have hApply := congrArg e.symm hAct
      rw [e.symm_apply_apply] at hApply
      change (coord.symm (embedAdF (vχ n (ASDAdjoint.deckCoordinates ν j z)))) _ =
        C.isotropy j ((coord.symm (embedAdF (vχ n z))) v)
      rw [hCoordSymmEmbed, hCoordSymmEmbed, ← hg₁ z, ← hApply, hg₂]
  have hApproxQ (word : Word) (hw : word.length ≤ k) :
      (∀ n, (fun z : V => approxQ word n z) =ᵐ[mQ] wordDeriv word (coord ∘ θ n)) ∧
      Tendsto (approxQ word) atTop (𝓝 (jetsQ word)) := by
    refine ⟨fun n => ?_, (K_lp.continuous.tendsto _).comp (hApproxQ₀ word hw).2⟩
    have hComp : coord ∘ θ n = embedAdF.toLinearIsometry.toContinuousLinearMap ∘ vχ n := by
      funext z
      exact coord.apply_symm_apply (embedAdF (vχ n z))
    rw [hComp, wordDeriv_clm_comp embedAdF.toLinearIsometry.toContinuousLinearMap (hvχProps n).1 word]
    filter_upwards [encodeLp_coeFn mQ (approxQ₀ word n), (hApproxQ₀ word hw).1 n] with z hz1 hz2
    exact hz1.trans (congrArg embedAdF hz2)
  have hRet := hB1437Return θ jetsQ approxQ hθProps hApproxQ
  let x : X := hRet.choose
  have hRet1 := hRet.choose_spec
  let core : ℕ → Core := hRet1.choose
  have hRet2 := hRet1.choose_spec
  have hCoreLim := hRet2.2.1
  have hxBound := hRet2.2.2.1
  have hxSupp := hRet2.2.2.2.2.1
  have hxZero := hRet2.2.2.2.2.2
  let T' : Tensor := fun q => β q • T q
  have hNativeSmul (q : P) : native0 T' q = β q • native0 T q :=
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b).map_smul (β q) (T q)
  have hT'Mem : MemLp (native0 T') 2 μ := by
    have hEq : native0 T' = fun q => β q • native0 T q := funext hNativeSmul
    rw [hEq]
    apply hTMem.of_le_mul (c := 1)
      (hβMeas.aestronglyMeasurable.smul hTMem.aestronglyMeasurable)
    refine Eventually.of_forall fun q => ?_
    change ‖β q • native0 T q‖ ≤ 1 * ‖native0 T q‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβ01 q).1, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hβ01 q).2
  have hPullOff :
      (fun z : Off => (coord.symm (jetsQ [] z.val)) 0) =ᵐ[mOff]
        fun z => C.fiberIsometry z (T' (pc z) 0) := by
    have hOnQ : (fun z : V => (coord.symm (jetsQ [] z)) 0) =ᵐ[mQ] fun z => χ z • u z := by
      filter_upwards [encodeLp_coeFn mQ (jetsQ₀ []), hJetsQ₀Zero, ae_mono hMQLe hJets0] with z hz1 hz2 hz3
      rw [hz1, hz2, hz3]
      rw [hCoordSymmEmbed, map_smul, e.symm_apply_apply]
    have hMeasDom : Measure.map (Subtype.val : Off → V) mOff ≤ mQ := by
      change Measure.map (Subtype.val : Off → V) (Measure.comap (Subtype.val : Off → V) mQ) ≤ mQ
      rw [hInc.map_comap]
      exact Measure.restrict_le_self
    have hOnOff : (fun z : Off => (coord.symm (jetsQ [] z.val)) 0) =ᵐ[mOff] fun z => χ z.val • u z.val :=
      hInc.ae_map_iff.mp (ae_mono hMeasDom hOnQ)
    have huOff : (fun z : Off => u z.val) =ᵐ[mOff] fun z => C.fiberIsometry z (T (pc z) 0) :=
      hMOffACMZ.ae_eq huRead
    filter_upwards [hOnOff, huOff] with z hz1 hz2
    rw [hz1, hz2, hχOff z]
    exact (map_smul (C.fiberIsometry z) (β (pc z)) (T (pc z) 0)).symm
  have hZeroPhys : (fun q : P => x.val.ofLp 0 q) =ᵐ[μ.restrict Phys] native0 T' :=
    hxZero T' hT'Mem hPullOff
  have hZeroAll : (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] native0 T' := by
    filter_upwards [(ae_restrict_iff' hPhysMeas).mp hZeroPhys, hxSupp 0] with q hIn hOut
    by_cases hq : q ∈ Phys
    · exact hIn hq
    · rw [hOut hq, hNativeSmul q, hβZero q hq, zero_smul]
      rfl
  refine ⟨x, core, hCoreLim, ?_, hxSupp, hZeroAll⟩
  let S_jets : ℝ := ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖
  have hTerm (j : Fin (k + 1)) (a : Fin j.val → Fin 4) :
      ‖jetsQ (List.ofFn a)‖ ≤ C_κ * D_euc * S_jets := by
    have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    calc
      ‖jetsQ (List.ofFn a)‖ = ‖K_lp (jetsQ₀ (List.ofFn a))‖ := rfl
      _ ≤ ‖K_lp‖ * ‖jetsQ₀ (List.ofFn a)‖ := K_lp.le_opNorm _
      _ ≤ C_κ * ‖jetsQ₀ (List.ofFn a)‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ ≤ C_κ * (D_euc * S_jets) := mul_le_mul_of_nonneg_left (hJetsQ₀Bound j.val a hj) hCκPos.le
      _ = C_κ * D_euc * S_jets := (mul_assoc _ _ _).symm
  have hSumJetsQ :
      (∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, ‖jetsQ (List.ofFn a)‖) ≤
        N_k * (C_κ * D_euc * S_jets) :=
    sum_fin_words_double_le k (C_κ * D_euc * S_jets)
      (fun j a => ‖jetsQ (List.ofFn a)‖) hTerm
  calc
    ‖x‖ ≤ D_1437 * ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, ‖jetsQ (List.ofFn a)‖ := hxBound
    _ ≤ D_1437 * (N_k * (C_κ * D_euc * S_jets)) := mul_le_mul_of_nonneg_left hSumJetsQ hD1437Pos.le
    _ = D * S_jets := by dsimp only [D]; ring

end KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch
