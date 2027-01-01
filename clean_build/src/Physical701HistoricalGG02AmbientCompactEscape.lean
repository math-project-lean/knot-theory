import Physical701HistoricalGG02ManifoldScalarPrefix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
inductive ambientPathLength (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (U : Set M) : M → M → ℝ → Prop where
  | leg (α : ℝ→M) (sm : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t)
       (inside : MapsTo α (Icc (0:ℝ) 1) U) :
       ambientPathLength G U (α 0) (α 1) (∫ t in (0:ℝ)..1,ambientSpeed I G α t)
  | join {a b c : M} {j k : ℝ} : ambientPathLength G U a b j → ambientPathLength G U b c k → ambientPathLength G U a c (j+k)

theorem ambientPathLength_nonneg {G} {U : Set M} {a b : M} {l : ℝ} (h : ambientPathLength I G U a b l) : 0≤l := by
  induction h with
  | leg α sm ins => exact intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _=>Real.sqrt_nonneg _)
  | join _ _ ih jh => exact add_nonneg ih jh

theorem ambientPathLength_mono {G} {U V : Set M} (sub : U⊆V) {a b : M} {l : ℝ} (h : ambientPathLength I G U a b l) :
    ambientPathLength I G V a b l := by
  induction h with
  | leg α sm ins => exact .leg _ sm (fun _ ht=>sub (ins ht))
  | join _ _ ih jh => exact .join ih jh

theorem ambientPath_scalar_budget
    {G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ}
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (F : M → ℝ) (sf : ContMDiff I 𝓘(ℝ,ℝ) 1 F) (K : ℝ) (hk : 0≤K)
    (bd : ∀ q v, (abs (α:=ℝ) (mfderiv I 𝓘(ℝ,ℝ) F q v))≤K*Real.sqrt (G q v v))
    (U : Set M) (barrier : ∀ q∉U,F q=1) {a b : M} {l : ℝ}
    (h : ambientPathLength I G univ a b l) :
    F b - F a ≤ K*l ∧ (F a+K*l<1 → ambientPathLength I G U a b l) := by
  induction h with
  | leg α sm _ =>
    have pre := actualAmbientScalarPrefix I G cg F sf K hk bd α sm
    refine ⟨pre 1 (by simp),?_⟩
    intro small
    apply ambientPathLength.leg _ sm
    intro t ht; by_contra hout
    have ct := pre t ht
    rw [barrier _ hout] at ct
    linarith
  | @join a m b j k h₁ h₂ ih jh =>
    have nj := ambientPathLength_nonneg I h₁
    have nk := ambientPathLength_nonneg I h₂
    rcases ih with ⟨lb,ia⟩; rcases jh with ⟨lc,ib⟩
    rw [mul_add]
    refine ⟨by linarith,fun sm=>.join (ia (by linarith [mul_nonneg hk nk])) (ib (by linarith))⟩

variable [CompactSpace M] [T2Space M]
theorem compactManifoldActualEscape
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (p : M) (U : Set M) (op : IsOpen U) (hp : p∈U) :
    ∃ V : Set M, IsOpen V ∧ p∈V ∧ V⊆U ∧ ∃ eps : ℝ,0<eps ∧
      ∀ a∈V,∀ b l, ambientPathLength I G univ a b l → l<eps → ambientPathLength I G U a b l := by
  classical
  obtain ⟨F,zero,one,_⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n:=1)
    (s:={p}) (t:=Uᶜ) isClosed_singleton op.isClosed_compl (by simpa using hp)
  have cl : Continuous (fun z : TangentBundle I M=>mfderiv I 𝓘(ℝ,ℝ) F z.proj z.2) :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).continuous).comp (F.contMDiff.continuous_tangentMap (by simp))
  obtain ⟨K,hk,bd⟩ := uniformPhysicalDualBound I G pos cg (mfderiv I 𝓘(ℝ,ℝ) F) cl
  let V := {q | F q < 1/2}
  have oV : IsOpen V := isOpen_lt F.contMDiff.continuous continuous_const
  have fp : F p=0 := zero (mem_singleton _)
  have cp : p∈V := by change F p<_; rw [fp]; norm_num
  have out (q : M) (h : q∉U) : F q=1 := one h
  have su : V⊆U := by intro q h; by_contra bad; change F q<1/2 at h; rw [out q bad] at h; norm_num at h
  refine ⟨V,oV,cp,su,1/(2*K),by positivity,?_⟩
  intro a ha b l h short
  have q := (lt_div_iff₀ (show 0<2*K by positivity)).mp short
  apply (ambientPath_scalar_budget I cg F F.contMDiff K hk.le bd U out h).2
  change F a<1/2 at ha
  nlinarith only [q,ha]
#print axioms ambientPath_scalar_budget
#print axioms compactManifoldActualEscape
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
