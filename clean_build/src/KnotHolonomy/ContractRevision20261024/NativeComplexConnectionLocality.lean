import KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization
import KnotHolonomy.ContractRevision20261024.NativeComplexBundleRealStructure

/-!
Complex scalar multiplication is smooth on the original complex line
atlas, viewed over a real base.  A complex Leibniz identity initially
specified only for globally smooth sections then holds on every open
smooth germ, by actual bump extension and native connection locality.
No replacement connection or extra compatibility axiom is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexConnectionLocality
open NativeCovariantLocalization

private theorem complex_multiplier_contMDiff (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) n
      (ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ)) :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ)).contDiff.contMDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] [∀ p, NormedSpace ℝ (V p)]
  [∀ p, IsScalarTower ℝ ℂ (V p)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]

omit [∀ p, IsScalarTower ℝ ℂ (V p)] [VectorBundle ℝ ℂ V] [∀ p, NormedSpace ℝ (V p)] in
theorem complex_smul_mdifferentiableAt {f : M → ℂ} {s : ∀ p, V p} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ)) (T% s) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ)) (T% (fun p => f p • s p)) x := by
  rw [mdifferentiableAt_section] at hs ⊢
  let e := trivializationAt ℂ V x
  have hm := ((complex_multiplier_contMDiff ∞).mdifferentiable (by simp) (f x)).comp x hf
  refine (hm.clm_apply hs).congr_of_eventuallyEq ?_
  apply eventually_of_mem (U := e.baseSet)
  · exact e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt ℂ V x)
  · intro p hp
    exact (e.linear ℂ hp).map_smul (f p) (s p)

omit [∀ p, IsScalarTower ℝ ℂ (V p)] [VectorBundle ℝ ℂ V] [∀ p, NormedSpace ℝ (V p)] in
theorem complex_smul_contMDiffWithinAt {n : ℕ∞ω} {U : Set M}
    {f : M → ℂ} {s : ∀ p, V p} {x : M}
    (hf : ContMDiffWithinAt I 𝓘(ℝ, ℂ) n f U x)
    (hs : ContMDiffWithinAt I (I.prod 𝓘(ℝ, ℂ)) n (T% s) U x) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, ℂ)) n (T% (fun p => f p • s p)) U x := by
  rw [contMDiffWithinAt_section] at hs ⊢
  let e := trivializationAt ℂ V x
  have hm := ((complex_multiplier_contMDiff n) (f x)).comp_contMDiffWithinAt x hf
  refine (hm.clm_apply hs).congr_of_eventuallyEq ?_ ?_
  · apply eventually_of_mem (U := e.baseSet)
    · exact mem_nhdsWithin_of_mem_nhds
        (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt ℂ V x))
    · intro p hp
      exact (e.linear ℂ hp).map_smul (f p) (s p)
  · exact (e.linear ℂ (FiberBundle.mem_baseSet_trivializationAt ℂ V x)).map_smul (f x) (s x)

omit [∀ p, IsScalarTower ℝ ℂ (V p)] [VectorBundle ℝ ℂ V] [∀ p, NormedSpace ℝ (V p)] in
theorem complex_smul_contMDiffOn {n : ℕ∞ω} {U : Set M}
    {f : M → ℂ} {s : ∀ p, V p}
    (hf : ContMDiffOn I 𝓘(ℝ, ℂ) n f U)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, ℂ)) n (T% s) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, ℂ)) n (T% (fun p => f p • s p)) U :=
  fun p hp => complex_smul_contMDiffWithinAt I (hf p hp) (hs p hp)

/-- Exactly the global complex Leibniz clause of the original line
compatibility condition, isolated for use by a local calculation. -/
def GlobalComplexLeibniz (b : CovariantDerivative I ℂ V) : Prop :=
  ∀ (f : M → ℂ) (s : ∀ p, V p),
    ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s) →
    ∀ p v, b (fun q => f q • s q) p v =
      f p • b s p v + (mvfderiv I f p v) • s p

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

omit [∀ p, IsScalarTower ℝ ℂ (V p)] in
/-- The original global clause supplies the same actual connection's
complex Leibniz rule on arbitrary open smooth germs. -/
theorem complexLeibniz_on_open (b : CovariantDerivative I ℂ V)
    (hC : GlobalComplexLeibniz I b) {U : Set M} (hU : IsOpen U)
    {f : M → ℂ} {s : ∀ p, V p}
    (hf : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f U)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s) U)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    b (fun q => f q • s q) x v =
      f x • b s x v + (mvfderiv I f x v) • s x := by
  obtain ⟨g, hg, hgf⟩ := exists_smooth_function_germ_on_open I hU hf hx
  obtain ⟨t, ht, hts⟩ := exists_smooth_section_germ_on_open I hU hs hx
  have hft := complex_smul_contMDiffOn I hf hs
  have hgt := complex_smul_contMDiffOn I (U := Set.univ) hg.contMDiffOn ht.contMDiffOn
  have hsx := (hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have htx := (ht x).mdifferentiableAt (by simp)
  have hbs : b s x = b t x :=
    b.isCovariantDerivativeOn.congr_of_eventuallyEq hsx htx
      (s := Set.univ) (by simp) (hts.mono fun p hp => hp.symm)
  have hbp : b (fun p => f p • s p) x = b (fun p => g p • t p) x := by
    apply b.isCovariantDerivativeOn.congr_of_eventuallyEq
      ((hft.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((contMDiffOn_univ.mp hgt x).mdifferentiableAt (by simp)) (s := Set.univ) (by simp)
    filter_upwards [hgf, hts] with p hgp htp
    rw [hgp, htp]
  have hdg : mvfderiv I g x = mvfderiv I f x :=
    hgf.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℂ))
  rw [hbp, hC g t hg ht, hgf.self_of_nhds, ← hbs, hdg, hts.self_of_nhds]

end KnotHolonomy.ContractRevision20261024.NativeComplexConnectionLocality
