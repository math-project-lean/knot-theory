import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactPositiveStay
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Compactness promotes actual local collar injectivity to global
injectivity for one uniform positive time. The scalar clock is used only to
identify times; compact off-diagonal separation identifies base points. -/
theorem compact_collar_injective_of_local {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Set X) (hS : IsCompact S) (γ : X × ℝ → X) (A : ℝ) (hA : 0 < A)
    (hc : ContinuousOn γ (S ×ˢ Set.Ico 0 A)) (hi : ∀ b ∈ S, γ (b,0) = b)
    (r : X → ℝ) (hr : ∀ b ∈ S, ∀ t ∈ Set.Ico 0 A, r (γ (b,t)) = t)
    (hloc : ∀ p ∈ S, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∃ a : ℝ, 0 < a ∧
      InjOn γ ((U ∩ S) ×ˢ Set.Ico 0 a)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ A ∧ InjOn γ (S ×ˢ Set.Ico 0 δ) := by
  classical
  choose U hU hpU a ha hinj using (fun p : S => hloc p.val p.property)
  have hcover : S ⊆ ⋃ p : S, U p := by
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hpU ⟨b,hb⟩⟩
  obtain ⟨s,hsc⟩ := hS.elim_finite_subcover U hU hcover
  obtain ⟨c,hcpos,hca⟩ := finite_positive_common_bound s a (fun p _ => ha p)
  let O : Set (X × X) := ⋃ p ∈ s, U p ×ˢ U p
  have hO : IsOpen O := isOpen_iUnion (fun p => isOpen_iUnion (fun _ => (hU p).prod (hU p)))
  let K : Set (X × X) := (S ×ˢ S) ∩ Oᶜ
  have hK : IsCompact K := (hS.prod hS).inter_right hO.isClosed_compl
  have hneq (bc : X × X) (hbc : bc ∈ K) : bc.1 ≠ bc.2 := by
    intro h
    rcases mem_iUnion.mp (hsc hbc.1.1) with ⟨p,hp⟩
    rcases mem_iUnion.mp hp with ⟨hps,hbp⟩
    apply hbc.2
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hps,⟨hbp,h ▸ hbp⟩⟩⟩
  let F : (X × X) × ℝ → X × X := fun z => (γ (z.1.1,z.2),γ (z.1.2,z.2))
  have hF : ContinuousOn F (K ×ˢ Set.Ico 0 A) := by
    have hm1 : ContinuousOn (fun z : (X × X) × ℝ => (z.1.1,z.2)) (K ×ˢ Set.Ico 0 A) :=
      (continuous_fst.fst.prodMk continuous_snd).continuousOn
    have hm2 : ContinuousOn (fun z : (X × X) × ℝ => (z.1.2,z.2)) (K ×ˢ Set.Ico 0 A) :=
      (continuous_fst.snd.prodMk continuous_snd).continuousOn
    exact (hc.comp hm1 (fun z hz => ⟨hz.1.1.1,hz.2⟩)).prodMk
      (hc.comp hm2 (fun z hz => ⟨hz.1.1.2,hz.2⟩))
  have hNe : IsOpen {z : X × X | z.1 ≠ z.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hbase : ∀ bc ∈ K, F (bc,0) ∈ {z : X × X | z.1 ≠ z.2} := by
    intro bc hbc
    change γ (bc.1,0) ≠ γ (bc.2,0)
    rw [hi bc.1 hbc.1.1,hi bc.2 hbc.1.2]
    exact hneq bc hbc
  obtain ⟨b,hb,hbA,hstay⟩ := compact_positive_uniform_stay K hK F A hA hF _ hNe hbase
  refine ⟨min b c,lt_min hb hcpos,le_trans (min_le_left _ _) hbA,?_⟩
  intro z hz w hw hzw
  have htA : z.2 ∈ Set.Ico 0 A :=
    ⟨hz.2.1,lt_of_lt_of_le hz.2.2 (le_trans (min_le_left _ _) hbA)⟩
  have hsA : w.2 ∈ Set.Ico 0 A :=
    ⟨hw.2.1,lt_of_lt_of_le hw.2.2 (le_trans (min_le_left _ _) hbA)⟩
  have htime : z.2 = w.2 := by
    have h := congrArg r hzw
    rw [hr z.1 hz.1 z.2 htA,hr w.1 hw.1 w.2 hsA] at h
    exact h
  by_cases hnear : (z.1,w.1) ∈ O
  · rcases mem_iUnion.mp hnear with ⟨p,hp⟩
    rcases mem_iUnion.mp hp with ⟨hps,hpair⟩
    have hδa := le_trans (min_le_right b c) (hca p hps)
    exact hinj p ⟨⟨hpair.1,hz.1⟩,hz.2.1,lt_of_lt_of_le hz.2.2 hδa⟩
      ⟨⟨hpair.2,hw.1⟩,hw.2.1,lt_of_lt_of_le hw.2.2 hδa⟩ hzw
  · have hstay' := hstay (z.1,w.1) ⟨⟨hz.1,hw.1⟩,hnear⟩ z.2
      ⟨hz.2.1,lt_of_lt_of_le hz.2.2 (min_le_left _ _)⟩
    change γ (z.1,z.2) ≠ γ (w.1,z.2) at hstay'
    have hwtime : γ (w.1,z.2) = γ w := by rw [htime]
    exact False.elim (hstay' (hzw.trans hwtime.symm))

#print axioms compact_collar_injective_of_local
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
