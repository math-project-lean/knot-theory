import KnotHolonomy.ProofExecution20261113.FourCoordinateQuantitativeSmoothFourierRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalASDSameReciprocalCoverOperatorIsItsDensityFormalAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAllLocalWeakWordsRecoverTheSameSmoothPhysicalColor

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1380:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1380_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_2d75d7400969_B1380_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"


private abbrev X := Model 4
private abbrev Word := List (Fin 4)
private abbrev volX : Measure X := volume
private abbrev direction (i : Fin 4) : X := EuclideanSpace.single i (1 : ℝ)
private abbrev d {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → F) (i : Fin 4) (x : X) : F := fderiv ℝ f x (direction i)

private def localScalarWeak (U : Set X) (i : Fin 4) (f g : X → ℝ) : Prop :=
  ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ x, g x * ψ x ∂(volX.restrict U)) = -(∫ x, f x * d ψ i x ∂(volX.restrict U))

private def wholeScalarWeak (i : Fin 4) (f g : X → ℝ) : Prop :=
  ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, g x * ψ x ∂volX) = -(∫ x, f x * d ψ i x ∂volX)

private theorem direction_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (d f i) :=
  (ContinuousLinearMap.apply ℝ F (direction i)).contDiff.comp (hf.fderiv_right (by simp))

private theorem outside_zero {K : Set X} {η : X → ℝ} (hη : tsupport η ⊆ K)
    {x : X} (hx : x ∉ K) : η x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hx' => hx (hη hx'))

private theorem common_integral {U : Set X} (hU : MeasurableSet U) (f : X → ℝ)
    (hf : ∀ x ∉ U, f x = 0) :
    (∫ x, f x ∂(volX.restrict U)) = ∫ x, f x ∂volX := by
  have h : U.indicator f = f := by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,hf x hx]
  rw [← integral_indicator hU,h]

private theorem localized_term_memLp {U K : Set X} (hU : MeasurableSet U)
    (hK : IsCompact K) (hKU : K ⊆ U) {η f : X → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηK : tsupport η ⊆ K) (hf : MemLp f 2 (volX.restrict U)) :
    MemLp (fun x => η x * f x) 2 volX := by
  obtain ⟨N,hN⟩ := hK.exists_bound_of_continuousOn hη.continuous.continuousOn
  have hR : MemLp (fun x => η x * f x) 2 (volX.restrict U) := by
    apply (hf.const_mul N).mono (hη.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    change ‖η x * f x‖ ≤ ‖N * f x‖
    simp only [norm_mul,Real.norm_eq_abs N]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hx : x ∈ K
    · exact (hN x hx).trans (le_abs_self _)
    · simp [outside_zero hηK hx]
  have he : U.indicator (fun x => η x * f x) = (fun x => η x * f x) := by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,outside_zero hηK (fun h => hx (hKU h)),zero_mul]
  exact he ▸ (memLp_indicator_iff_restrict hU).mpr hR

private theorem weak_of_cutoff_product {U K : Set X} (hU : MeasurableSet U)
    (hK : IsCompact K) (hKU : K ⊆ U) {η f g : X → ℝ} {i : Fin 4}
    (hη : ContDiff ℝ ∞ η) (hηK : tsupport η ⊆ K) (hf : MemLp f 2 (volX.restrict U))
    (hg : MemLp g 2 (volX.restrict U)) (hw : localScalarWeak U i f g) :
    wholeScalarWeak i (fun x => η x * f x) (fun x => d η i x * f x + η x * g x) := by
  intro ψ hψ hψC
  let m := volX.restrict U
  have hηComp : HasCompactSupport η := hK.of_isClosed_subset isClosed_closure hηK
  have hDηK : tsupport (d η i) ⊆ K := (tsupport_fderiv_apply_subset ℝ (direction i)).trans hηK
  have hηf : MemLp (fun x => η x * f x) 2 m := (localized_term_memLp hU hK hKU hη hηK hf).mono_measure Measure.restrict_le_self
  have hηg : MemLp (fun x => η x * g x) 2 m := (localized_term_memLp hU hK hKU hη hηK hg).mono_measure Measure.restrict_le_self
  have hdηf : MemLp (fun x => d η i x * f x) 2 m := (localized_term_memLp hU hK hKU (direction_smooth hη i) hDηK hf).mono_measure
    Measure.restrict_le_self
  have hψ₂ : MemLp ψ 2 m :=
    (hψ.continuous.memLp_of_hasCompactSupport hψC (μ := volX)).mono_measure Measure.restrict_le_self
  have hdψ₂ : MemLp (d ψ i) 2 m :=
    ((direction_smooth hψ i).continuous.memLp_of_hasCompactSupport
      (hψC.fderiv_apply ℝ (direction i)) (μ := volX)).mono_measure Measure.restrict_le_self
  have hTest := hw (fun x => η x * ψ x) (hη.mul hψ) hηComp.mul_right
    (tsupport_mul_subset_left.trans (hηK.trans hKU))
  have hL : (∫ x, g x * (η x * ψ x) ∂m) = ∫ x, (η x * g x) * ψ x ∂m :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hR : (∫ x, f x * d (fun q => η q * ψ q) i x ∂m) =
      (∫ x, (η x * f x) * d ψ i x ∂m) + ∫ x, (d η i x * f x) * ψ x ∂m := by
    have hpt (x : X) : f x * d (fun q => η q * ψ q) i x =
        (η x * f x) * d ψ i x + (d η i x * f x) * ψ x := by
      simp only [d,fderiv_fun_mul (hη.differentiable (by simp) x)
        (hψ.differentiable (by simp) x),add_apply,smul_apply,smul_eq_mul]
      ring
    exact (integral_congr_ae (Eventually.of_forall hpt)).trans
      (integral_add (hηf.integrable_mul hdψ₂) (hdηf.integrable_mul hψ₂))
  have hSum : (∫ x, (d η i x * f x + η x * g x) * ψ x ∂m) =
      (∫ x, (d η i x * f x) * ψ x ∂m) + ∫ x, (η x * g x) * ψ x ∂m := by
    simp only [add_mul]
    exact integral_add (hdηf.integrable_mul hψ₂) (hηg.integrable_mul hψ₂)
  have he : (∫ x, (d η i x * f x + η x * g x) * ψ x ∂m) =
      -(∫ x, (η x * f x) * d ψ i x ∂m) := by
    change (∫ x, g x * (η x * ψ x) ∂m) = -(∫ x, f x * d (fun q => η q * ψ q) i x ∂m) at hTest
    rw [hL,hR] at hTest
    rw [hSum]
    linarith
  have hzero (x : X) (hx : x ∉ U) : η x = 0 ∧ d η i x = 0 :=
    ⟨outside_zero hηK (fun hh => hx (hKU hh)),outside_zero hDηK (fun hh => hx (hKU hh))⟩
  rw [common_integral hU _ (fun x hx => by simp [(hzero x hx).1,(hzero x hx).2]),
    common_integral hU _ (fun x hx => by simp [(hzero x hx).1])] at he
  exact he

private abbrev Term := (X → ℝ) × Word

private def expandTerm (i : Fin 4) (t : Term) : List Term :=
  [(d t.1 i,t.2), (t.1,i :: t.2)]

private def terms (χ : X → ℝ) : Word → List Term
  | [] => [(χ,[])]
  | i :: w => (terms χ w).flatMap (expandTerm i)

private def TermGood (K : Set X) (n : ℕ) (t : Term) : Prop :=
  ContDiff ℝ ∞ t.1 ∧ tsupport t.1 ⊆ K ∧ t.2.length ≤ n

private theorem expand_good {K : Set X} {n : ℕ} {t a : Term} {i : Fin 4}
    (h : TermGood K n t) (ha : a ∈ expandTerm i t) : TermGood K (n+1) a := by
  simp [expandTerm] at ha
  rcases ha with rfl | rfl
  · exact ⟨direction_smooth h.1 i,(tsupport_fderiv_apply_subset ℝ (direction i)).trans h.2.1,
      h.2.2.trans (Nat.le_succ n)⟩
  · exact ⟨h.1,h.2.1,Nat.succ_le_succ h.2.2⟩

private theorem terms_good {K : Set X} {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ K) :
    ∀ (w : Word) (t : Term), t ∈ terms χ w → TermGood K w.length t := by
  intro w
  induction w with
  | nil =>
      intro t ht
      simp only [terms,List.mem_singleton] at ht
      subst t
      exact ⟨hχ,hχK,Nat.le_refl 0⟩
  | cons i w ih =>
      intro t ht
      obtain ⟨a, ha, ht'⟩ := List.mem_flatMap.mp ht
      exact expand_good (ih a ha) ht'

private def evaluate (f : Word → X → ℝ) (l : List Term) (x : X) : ℝ :=
  (l.map (fun t => t.1 x * f t.2 x)).sum

private theorem eval_cons (f : Word → X → ℝ) (t : Term) (l : List Term) (x : X) :
    evaluate f (t :: l) x = t.1 x * f t.2 x + evaluate f l x := rfl

private theorem eval_expansion (f : Word → X → ℝ) (i : Fin 4) (t : Term) (l : List Term) (x : X) :
    evaluate f ((t :: l).flatMap (expandTerm i)) x =
      (d t.1 i x * f t.2 x + t.1 x * f (i :: t.2) x) + evaluate f (l.flatMap (expandTerm i)) x := by
  simp [List.flatMap_cons,evaluate,expandTerm,add_assoc]

private theorem eval_mem {U K : Set X} {r n : ℕ} (hn : n ≤ r)
    (hU : MeasurableSet U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : Word → X → ℝ} (hf : ∀ w, w.length ≤ r → MemLp (f w) 2 (volX.restrict U)) :
    ∀ (l : List Term), (∀ t ∈ l, TermGood K n t) →
      MemLp (evaluate f l) 2 volX ∧ Function.support (evaluate f l) ⊆ K := by
  intro l
  induction l with
  | nil =>
      intro _
      exact ⟨MemLp.zero,by simp [evaluate]⟩
  | cons t l ih =>
      intro hl
      have ht := hl t List.mem_cons_self
      obtain ⟨hm,hs⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      have htM := localized_term_memLp hU hK hKU ht.1 ht.2.1 (hf _ (ht.2.2.trans hn))
      refine ⟨?_,?_⟩
      · exact htM.add hm
      · intro x hx
        by_contra hout
        apply hx
        rw [eval_cons,outside_zero ht.2.1 hout,zero_mul,zero_add]
        exact notMem_support.mp (fun h => hout (hs h))

private theorem eval_step {U K : Set X} {r n : ℕ} (hn : n < r)
    (hU : MeasurableSet U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : Word → X → ℝ} (hf : ∀ w, w.length ≤ r → MemLp (f w) 2 (volX.restrict U))
    (hw : ∀ w i, w.length < r → localScalarWeak U i (f w) (f (i :: w))) (i : Fin 4) :
    ∀ (l : List Term), (∀ t ∈ l, TermGood K n t) →
      wholeScalarWeak i (evaluate f l) (evaluate f (l.flatMap (expandTerm i))) := by
  intro l
  induction l with
  | nil =>
      intro _ ψ _ _
      simp [evaluate]
  | cons t l ih =>
      intro hl ψ hψ hψC
      have ht := hl t List.mem_cons_self
      have hl' (a : Term) (ha : a ∈ l) := hl a (List.mem_cons_of_mem _ ha)
      have hwOld := ih hl' ψ hψ hψC
      have hF := hf t.2 (ht.2.2.trans hn.le)
      have hG := hf (i :: t.2) (Nat.succ_le_of_lt (ht.2.2.trans_lt hn))
      have hwHead := weak_of_cutoff_product hU hK hKU ht.1 ht.2.1 hF hG
        (hw t.2 i (ht.2.2.trans_lt hn)) ψ hψ hψC
      have hψ₂ : MemLp ψ 2 volX := hψ.continuous.memLp_of_hasCompactSupport hψC
      have hdψ₂ : MemLp (d ψ i) 2 volX := (direction_smooth hψ i).continuous.memLp_of_hasCompactSupport
        (hψC.fderiv_apply ℝ (direction i))
      have hOld₂ := (eval_mem hn.le hU hK hKU hf l hl').1
      have hNew₂ := (eval_mem (Nat.succ_le_of_lt hn) hU hK hKU hf (l.flatMap (expandTerm i))
        (fun a ha => by
          obtain ⟨b,hb,hba⟩ := List.mem_flatMap.mp ha
          exact expand_good (hl' _ hb) hba)).1
      have hH₀ := localized_term_memLp hU hK hKU ht.1 ht.2.1 hF
      have hH₁ := (localized_term_memLp hU hK hKU (direction_smooth ht.1 i)
        ((tsupport_fderiv_apply_subset ℝ (direction i)).trans ht.2.1) hF).add
          (localized_term_memLp hU hK hKU ht.1 ht.2.1 hG)
      have hL : (∫ x, evaluate f ((t :: l).flatMap (expandTerm i)) x * ψ x ∂volX) =
          (∫ x, (d t.1 i x * f t.2 x + t.1 x * f (i :: t.2) x) * ψ x ∂volX) +
            ∫ x, evaluate f (l.flatMap (expandTerm i)) x * ψ x ∂volX := by
        refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans
          (integral_add (hH₁.integrable_mul hψ₂) (hNew₂.integrable_mul hψ₂))
        change _ = (d t.1 i x * f t.2 x + t.1 x * f (i :: t.2) x) * ψ x +
          evaluate f (l.flatMap (expandTerm i)) x * ψ x
        rw [eval_expansion,add_mul]
      have hR : (∫ x, evaluate f (t :: l) x * d ψ i x ∂volX) =
          (∫ x, (t.1 x * f t.2 x) * d ψ i x ∂volX) + ∫ x, evaluate f l x * d ψ i x ∂volX := by
        refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans
          (integral_add (hH₀.integrable_mul hdψ₂) (hOld₂.integrable_mul hdψ₂))
        change _ = (t.1 x * f t.2 x) * d ψ i x + evaluate f l x * d ψ i x
        rw [eval_cons,add_mul]
      rw [hL,hR,hwHead,hwOld]
      ring

run_cmd recordBoundary "SAME_CUTOFF_WORD_TABLES"

private abbrev CF := EuclideanSpace ℂ (Fin 2 × Fin 2)
private def firstColor : CF := EuclideanSpace.single (0,0) (1 : ℂ)
private def embed : ℝ →L[ℝ] CF := (ContinuousLinearMap.id ℝ ℝ).smulRight firstColor
private def project : CF →L[ℝ] ℝ :=
  (RCLike.reCLM : ℂ →L[ℝ] ℝ).comp ((innerSL ℂ firstColor).restrictScalars ℝ)
private def testRead : CF →L[ℝ] ℂ :=
  (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp ((innerSL ℂ firstColor).restrictScalars ℝ)

private theorem project_embed (a : ℝ) : project (embed a) = a := by
  have hNorm : ‖firstColor‖ = 1 := by simp [firstColor]
  change (inner ℂ firstColor (a • firstColor)).re = a
  rw [inner_smul_right_eq_smul,inner_self_eq_one_of_norm_eq_one hNorm]
  simp

private theorem comp_direction {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (A : F →L[ℝ] H)
    {f : X → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (x : X) :
    d (A ∘ f) i x = A (d f i x) := by
  have hp := (A.hasFDerivAt).comp x ((hf.differentiable (by simp) x).hasFDerivAt)
  exact congrArg (fun L : X →L[ℝ] H => L (direction i)) hp.fderiv

private theorem test_projection {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : CF →L[ℝ] H) {ψ : X → CF} (hψ : ContDiff ℝ ∞ ψ) (hψC : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (A ∘ ψ) ∧ HasCompactSupport (A ∘ ψ) :=
  ⟨A.contDiff.comp hψ,hψC.comp_left A.map_zero⟩

private theorem test_embed_inner (z : CF) (a : ℝ) :
    inner ℂ z (embed a) = (a : ℂ) * testRead z := by
  change inner ℂ z (a • firstColor) = (a : ℂ) * star (inner ℂ firstColor z)
  rw [show a • firstColor = (a : ℂ) • firstColor from
      (IsScalarTower.algebraMap_smul ℂ a firstColor).symm,
    inner_smul_right]
  exact congrArg (fun s : ℂ => (a : ℂ) * s) ((inner_conj_symm (𝕜 := ℂ) z firstColor).symm)

private theorem support_embed {K : Set X} {f : X → ℝ} (hf : Function.support f ⊆ K) :
    Function.support (embed ∘ f) ⊆ K := by
  intro x hx
  by_contra hout
  apply hx
  have hz : f x = 0 := notMem_support.mp (fun h => hout (hf h))
  exact (congrArg embed hz).trans embed.map_zero

private theorem lift_weak {f g : X → ℝ} {i : Fin 4} (hf : MemLp f 2 volX)
    (hg : MemLp g 2 volX) (hw : wholeScalarWeak i f g) :
    ∀ ψ : X → CF, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x => inner ℂ (ψ x) (embed (g x))) volX ∧
      Integrable (fun x => inner ℂ (d ψ i x) (embed (f x))) volX ∧
      (∫ x, inner ℂ (ψ x) (embed (g x)) ∂volX) =
        -(∫ x, inner ℂ (d ψ i x) (embed (f x)) ∂volX) := by
  intro ψ hψ hψC
  let tr : CF →L[ℝ] ℝ := (RCLike.reCLM : ℂ →L[ℝ] ℝ).comp testRead
  let ti : CF →L[ℝ] ℝ := (RCLike.imCLM : ℂ →L[ℝ] ℝ).comp testRead
  obtain ⟨hr,hrC⟩ := test_projection tr hψ hψC
  obtain ⟨hi,hiC⟩ := test_projection ti hψ hψC
  have hrw := hw (tr ∘ ψ) hr hrC
  have hiw := hw (ti ∘ ψ) hi hiC
  simp only [Function.comp_apply, comp_direction tr hψ i, comp_direction ti hψ i] at hrw hiw
  have hG : MemLp (Complex.ofRealCLM ∘ g) 2 volX := hg.continuousLinearMap_comp _
  have hF : MemLp (Complex.ofRealCLM ∘ f) 2 volX := hf.continuousLinearMap_comp _
  have hψ₂ : MemLp ψ 2 volX := hψ.continuous.memLp_of_hasCompactSupport hψC
  have hd₂ : MemLp (d ψ i) 2 volX :=
    (direction_smooth hψ i).continuous.memLp_of_hasCompactSupport
      (hψC.fderiv_apply ℝ (direction i))
  let L : X → ℂ := fun x => (g x : ℂ) * testRead (ψ x)
  let R : X → ℂ := fun x => (f x : ℂ) * testRead (d ψ i x)
  have hL : Integrable L volX := hG.integrable_mul (hψ₂.continuousLinearMap_comp testRead)
  have hR : Integrable R volX := hF.integrable_mul (hd₂.continuousLinearMap_comp testRead)
  have hLE : (fun x => inner ℂ (ψ x) (embed (g x))) = L :=
    funext fun x => test_embed_inner _ _
  have hRE : (fun x => inner ℂ (d ψ i x) (embed (f x))) = R :=
    funext fun x => test_embed_inner _ _
  rw [hLE,hRE]
  refine ⟨hL,hR,?_⟩
  apply Complex.ext
  · have hLc : (∫ x, L x ∂volX).re = ∫ x, (L x).re ∂volX := (integral_re hL).symm
    have hRc : (∫ x, R x ∂volX).re = ∫ x, (R x).re ∂volX := (integral_re hR).symm
    rw [Complex.neg_re,hLc,hRc]
    simpa [L,R,tr,Complex.mul_re] using hrw
  · have hLc : (∫ x, L x ∂volX).im = ∫ x, (L x).im ∂volX := (integral_im hL).symm
    have hRc : (∫ x, R x ∂volX).im = ∫ x, (R x).im ∂volX := (integral_im hR).symm
    rw [Complex.neg_im,hLc,hRc]
    simpa [L,R,ti,Complex.mul_im] using hiw

open scoped FourierTransform

private theorem smooth_scalar_from_local_words {U : Set X} (hU : MeasurableSet U)
    (χ : X → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχC : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (f : X → ℝ)
    (hWords : ∀ r : ℕ, ∃ j : Word → X → ℝ, j [] = f ∧
      (∀ w, w.length ≤ r → MemLp (j w) 2 (volX.restrict U)) ∧
      ∀ w i, w.length < r → localScalarWeak U i (j w) (j (i :: w))) :
    ∃ s : X → ℝ, ContDiff ℝ ∞ s ∧ Function.support s ⊆ tsupport χ ∧
      s =ᵐ[volX] (fun x => χ x * f x) := by
  let K := tsupport χ
  let fun0 : X → ℝ := fun x => χ x * f x
  let uC := embed ∘ fun0
  have hTables (r : ℕ) :
      ∃ v : Word → X → ℝ, v [] = fun0 ∧
        (∀ w, w.length ≤ r → MemLp (v w) 2 volX ∧ Function.support (v w) ⊆ K) ∧
        ∀ w i, w.length < r → wholeScalarWeak i (v w) (v (i :: w)) := by
    obtain ⟨j,hj,hMem,hWD⟩ := hWords r
    let v := fun w => evaluate j (terms χ w)
    refine ⟨v,?_,?_,?_⟩
    · funext x
      simp [v,terms,evaluate,hj,fun0]
    · intro w hw
      exact eval_mem hw hU hχC hχU hMem _ (terms_good hχ subset_rfl w)
    · intro w i hw
      exact eval_step hw hU hχC hχU hMem hWD i _ (terms_good hχ subset_rfl w)
  obtain ⟨v,hv,hvMem,_⟩ := hTables 0
  have h₀ : MemLp fun0 2 volX ∧ Function.support fun0 ⊆ K := hv ▸ hvMem [] (by simp)
  have huC : MemLp uC 2 volX := h₀.1.continuousLinearMap_comp embed
  obtain ⟨hSmooth,hAE,hSupport,_⟩ :=
    FourCoordinateQuantitativeSmoothFourierRepresentative.original_compact_word_fourier_inverse_has_uniform_supremum_bound.2.2
      K uC hχC (support_embed h₀.2) huC (by
        intro r
        obtain ⟨w,hw,hMem,hWD⟩ := hTables r
        refine ⟨fun w' => embed ∘ w w',congrArg (fun f => embed ∘ f) hw,?_,?_⟩
        · intro q hq
          exact ⟨(hMem q hq).1.continuousLinearMap_comp embed,support_embed (hMem q hq).2⟩
        · intro q i hq
          exact lift_weak (hMem q hq.le).1 (hMem (i :: q) (Nat.succ_le_of_lt hq)).1 (hWD q i hq))
  let s : X → ℝ := project ∘ (𝓕⁻ (𝓕 uC))
  refine ⟨s,project.contDiff.comp hSmooth,?_,?_⟩
  · intro x hx
    apply hSupport
    intro hz
    apply hx
    change project ((𝓕⁻ (𝓕 uC)) x) = 0
    rw [hz,project.map_zero]
  · filter_upwards [hAE] with x hx
    change project ((𝓕⁻ (𝓕 uC)) x) = fun0 x
    rw [hx]
    exact project_embed (fun0 x)

run_cmd recordBoundary "COMPLEX_WORDS_AND_FIRST_COORDINATE"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_actual_local_measured_word_jets_supply_a_smooth_physical_representative :
let E := Model 4;
  let F := ASDAdjoint.AdjointModel;
  let dir : Fin 4 → E := fun i => EuclideanSpace.single i (1 : ℝ);
  let d := fun (v : E → F) (i : Fin 4) (x : E) => fderiv ℝ v x (dir i);
  ∀ U : Set E, IsOpen U →
    let vol := (volume : Measure E);
    let μ := vol.restrict U;
    let L := Lp F 2 μ;
    let Test := fun v : E → F => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U;
    ∀ (u : L),
      (∀ r : ℕ, ∃ jets : List (Fin 4) → L,
        jets [] = u ∧
        ∀ (w : List (Fin 4)) (i : Fin 4), w.length < r →
          ∀ v, Test v →
            (∫ x : E, inner ℝ (jets (i :: w) x) (v x) ∂μ) =
              -(∫ x : E, inner ℝ (jets w x) (d v i x) ∂μ)) →
      ∀ χ : E → ℝ,
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
        ∃ s : E → F,
          ContDiff ℝ ∞ s ∧ tsupport s ⊆ tsupport χ ∧
          s =ᵐ[vol] (fun x => χ x • u x) ∧
          ∀ W : Set E, (∀ x ∈ W, χ x = 1) →
            s =ᵐ[vol.restrict W] (fun x => u x) := by
  classical
  intro E F dir D U hOpen μ₀ μ L Test u hJets χ hχ hχC hχU
  let b := stdOrthonormalBasis ℝ F
  let I := Fin (Module.finrank ℝ F)
  have hEach (j : I) :
      ∃ s : X → ℝ, ContDiff ℝ ∞ s ∧ Function.support s ⊆ tsupport χ ∧
        s =ᵐ[volX] (fun x => χ x * inner ℝ (b j) (u x)) := by
    apply smooth_scalar_from_local_words hOpen.measurableSet χ hχ hχC hχU
      (fun x => inner ℝ (b j) (u x))
    intro r
    obtain ⟨jet,hBase,hTests⟩ := hJets r
    let jScalar : Word → X → ℝ := fun w x => inner ℝ (b j) (jet w x)
    refine ⟨jScalar,?_,?_,?_⟩
    · exact congrArg (fun t : L => fun x => inner ℝ (b j) (t x)) hBase
    · intro w _
      exact (Lp.memLp (jet w)).const_inner (b j)
    · intro w i hw ψ hψ hψC hψU
      let ψv : X → F := fun x => ψ x • b j
      have hψv : Test ψv := ⟨hψ.smul contDiff_const,hψC.smul_right,
        (tsupport_smul_subset_left ψ (fun _ : X => b j)).trans hψU⟩
      have h := hTests w i hw ψv hψv
      have hD (x : X) : D ψv i x = d ψ i x • b j := by
        change fderiv ℝ (fun x => ψ x • b j) x (direction i) = _
        rw [fderiv_fun_smul (hψ.differentiable (by simp) x) (differentiableAt_const (b j))]
        simp [d]
      have hPair (z : F) (a : ℝ) : inner ℝ z (a • b j) = inner ℝ (b j) z * a := by
        rw [real_inner_smul_right,real_inner_comm z (b j),mul_comm]
      change (∫ x, inner ℝ (jet (i :: w) x) (ψ x • b j) ∂μ) =
        -(∫ x, inner ℝ (jet w x) (D ψv i x) ∂μ) at h
      simp_rw [hD,hPair] at h
      exact h
  choose s hs hSupport hAE using hEach
  let result : X → F := fun x => ∑ j : I, s j x • b j
  have hResult : ContDiff ℝ ∞ result := by
    exact ContDiff.sum (s := Finset.univ) (fun j _ => (hs j).smul contDiff_const)
  have hResultSupport : tsupport result ⊆ tsupport χ := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hout
    have hz (j : I) : s j x = 0 := notMem_support.mp (fun h => hout (hSupport j h))
    apply hx
    simp [result,hz]
  have hAll : ∀ᵐ x ∂volX, ∀ j : I, s j x = χ x * inner ℝ (b j) (u x) :=
    ae_all_iff.mpr hAE
  have hEq : result =ᵐ[volX] (fun x => χ x • u x) := by
    filter_upwards [hAll] with x hx
    change ∑ j : I, s j x • b j = χ x • u x
    simp_rw [hx,mul_smul]
    rw [← Finset.smul_sum,b.sum_repr']
  refine ⟨result,hResult,hResultSupport,hEq,?_⟩
  intro W hW
  let S := {x : X | χ x = 1}
  have hS : MeasurableSet S := (isClosed_eq hχ.continuous continuous_const).measurableSet
  have hSub : W ⊆ S := fun x hx => hW x hx
  have hEqW : result =ᵐ[volX.restrict W] (fun x => χ x • u x) :=
    ae_mono Measure.restrict_le_self hEq
  have hOne : ∀ᵐ x ∂volX.restrict W, x ∈ S :=
    ae_mono (Measure.restrict_mono hSub le_rfl) (ae_restrict_mem hS)
  filter_upwards [hEqW,hOne] with x hx h1
  change χ x = 1 at h1
  exact hx.trans (by rw [h1,one_smul])

run_cmd recordBoundary "ACTUAL_SMOOTH_PHYSICAL_REPRESENTATIVE"

end KnotHolonomy.ProofExecution20261113.OriginalASDAllLocalWeakWordsRecoverTheSameSmoothPhysicalColor
