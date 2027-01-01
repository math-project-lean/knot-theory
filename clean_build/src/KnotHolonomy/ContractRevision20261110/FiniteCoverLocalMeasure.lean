import KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure
import Mathlib.Topology.Covering.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! A finite covering with the actual local sheet-volume law has the
literal normalized pushforward volume on its entire matching open set.
All hypotheses of this generic helper are discharged by the actual cap
caller; no geometric assumption is appended to the SOURCE contract. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal BigOperators
namespace KnotHolonomy.ContractRevision20261110.FiniteCoverLocalMeasure
open KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Refine every sheet of one finite trivialization simultaneously into
its already supplied local-volume neighborhood. -/
theorem exists_finite_cover_volume_neighborhood
    (π : X → Y) (hπ : Continuous π) (σ : Measure X) (τ : Measure Y)
    (D : Set Y) (hD : IsOpen D) (y : Y) (hy : y∈D)
    {I : Type*} [TopologicalSpace I] [Finite I]
    (heven : IsEvenlyCovered π y I)
    (hlocal : ∀ z,π z∈D → ∃ U : Set X,IsOpen U ∧ z∈U ∧
      ∀ A,MeasurableSet A → A⊆U → σ A=τ (π '' A)) :
    ∃ O : Set Y,IsOpen O ∧ y∈O ∧ O⊆D ∧
      (Measure.map π σ).restrict O=((Nat.card I : ℝ≥0∞) • τ).restrict O := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  letI : DiscreteTopology I := heven.1
  letI : MeasurableSpace I := borel I
  letI : BorelSpace I := ⟨rfl⟩
  obtain ⟨U,hyU,hU,hpreU,H,hH⟩ := heven.2
  let sec : U → I → X := fun u i => (H.symm (u,i)).val
  have hsec (u : U) (i : I) : π (sec u i)=u.val := by
    have h := hH (H.symm (u,i))
    simpa only [Homeomorph.apply_symm_apply] using h.symm
  have hsecContinuous (i : I) : Continuous (fun u : U => sec u i) :=
    continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
  choose L hLopen hLpoint hLlaw using
    (fun i : I => hlocal (sec ⟨y,hyU⟩ i) (by rw [hsec];exact hy))
  let T : Set U := (Subtype.val ⁻¹' D) ∩ ⋂ i : I,(fun u : U => sec u i) ⁻¹' L i
  have hT : IsOpen T :=
    (hD.preimage continuous_subtype_val).inter
      (isOpen_iInter_of_finite (fun i => (hLopen i).preimage (hsecContinuous i)))
  let O : Set Y := Subtype.val '' T
  have hO : IsOpen O := hU.isOpenMap_subtype_val T hT
  have hyO : y∈O := ⟨⟨y,hyU⟩,⟨hy,by simpa only [mem_iInter,mem_preimage] using hLpoint⟩,rfl⟩
  have hOD : O⊆D := by rintro z ⟨u,hu,rfl⟩;exact hu.1
  have hOU : O⊆U := by rintro z ⟨u,hu,rfl⟩;exact u.property
  have hcount (B : Set Y) (hB : MeasurableSet B) (hBO : B⊆O) :
      σ (π ⁻¹' B)=(Nat.card I : ℝ≥0∞)*τ B := by
    let A : I → Set X := fun i =>
      Subtype.val '' (H ⁻¹' ((Subtype.val ⁻¹' B) ×ˢ ({i} : Set I)))
    have hAm (i : I) : MeasurableSet (A i) := by
      apply hpreU.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
      exact H.continuous.measurable ((hB.preimage measurable_subtype_coe).prod (measurableSet_singleton i))
    have hAimage (i : I) : π '' A i=B := by
      ext b
      constructor
      · rintro ⟨z,⟨u,hu,rfl⟩,rfl⟩
        have hb : (H u).1.val∈B := hu.1
        exact (hH u) ▸ hb
      · intro hb
        let u : U := ⟨b,hOU (hBO hb)⟩
        refine ⟨sec u i,⟨H.symm (u,i),?_,rfl⟩,hsec u i⟩
        change H (H.symm (u,i))∈(Subtype.val ⁻¹' B) ×ˢ ({i} : Set I)
        simp only [Homeomorph.apply_symm_apply,mem_prod,mem_preimage,mem_singleton_iff,u]
        exact ⟨hb,trivial⟩
    have hAL (i : I) : A i⊆L i := by
      rintro z ⟨u,hu,rfl⟩
      have hb : π u.val∈B := (hH u) ▸ hu.1
      obtain ⟨v,hvT,hv⟩ := hBO hb
      have he : H u=(v,i) := Prod.ext (Subtype.ext ((hH u).trans hv.symm)) hu.2
      have hi := congrArg H.symm he
      simp only [Homeomorph.symm_apply_apply] at hi
      have hl := mem_iInter.mp hvT.2 i
      change (H.symm (v,i)).val∈L i at hl
      rwa [←hi] at hl
    have hdis : Pairwise (Disjoint on A) := by
      intro i j hij
      change Disjoint (A i) (A j)
      rw [Set.disjoint_left]
      rintro z ⟨u,hu,rfl⟩ ⟨v,hv,hvu⟩
      have he : v=u := Subtype.ext hvu
      subst v
      exact hij (hu.2.symm.trans hv.2)
    have hcover : (⋃ i,A i)=π ⁻¹' B := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        exact (hAimage i) ▸ mem_image_of_mem π hi
      · intro hz
        let u : π ⁻¹' U := ⟨z,hOU (hBO hz)⟩
        refine mem_iUnion_of_mem (H u).2 ⟨u,?_,rfl⟩
        refine ⟨?_,rfl⟩
        change (H u).1.val∈B
        rw [hH u]
        exact hz
    calc
      σ (π ⁻¹' B)=∑' i,σ (A i) := by rw [←hcover];exact measure_iUnion hdis hAm
      _=∑' _i : I,τ B := tsum_congr (fun i => (hLlaw i (A i) (hAm i) (hAL i)).trans (congrArg τ (hAimage i)))
      _=(Nat.card I : ℝ≥0∞)*τ B := by
        rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card]
        exact nsmul_eq_mul _ _
  refine ⟨O,hO,hyO,hOD,?_⟩
  apply Measure.ext
  intro B hB
  rw [Measure.restrict_apply hB,Measure.restrict_apply hB,
    Measure.map_apply hπ.measurable (hB.inter hO.measurableSet),Measure.smul_apply]
  exact hcount (B∩O) (hB.inter hO.measurableSet) inter_subset_right

/-- The same local law globalizes on an arbitrary open matching region.
Second countability supplies the countable cover; no finiteness of its
physical measure and no compactness of the punctured collar are assumed. -/
theorem normalizedCoverMeasure_restrict_eq
    [SecondCountableTopology Y]
    (n : ℕ) (hn : 0<n) (π : X → Y) (hπ : Continuous π)
    (σ : Measure X) (τ : Measure Y) (D : Set Y) (hD : IsOpen D)
    (hcover : ∀ y∈D,∃ (I : Type*) (_ : TopologicalSpace I) (_ : Finite I),
      IsEvenlyCovered π y I ∧ Nat.card I=n)
    (hlocal : ∀ z,π z∈D → ∃ U : Set X,IsOpen U ∧ z∈U ∧
      ∀ A,MeasurableSet A → A⊆U → σ A=τ (π '' A)) :
    (normalizedCoverMeasure n π σ).restrict D=τ.restrict D := by
  classical
  have hN (y : D) : ∃ O : Set Y,IsOpen O ∧ y.val∈O ∧ O⊆D ∧
      (Measure.map π σ).restrict O=((n : ℝ≥0∞) • τ).restrict O := by
    obtain ⟨I,tI,fI,he,hi⟩ := hcover y.val y.property
    letI := tI
    letI := fI
    obtain ⟨O,hO,hyO,hOD,hmeasure⟩ :=
      exists_finite_cover_volume_neighborhood π hπ σ τ D hD y.val y.property he hlocal
    exact ⟨O,hO,hyO,hOD,by simpa only [hi] using hmeasure⟩
  choose O hO hyO hOD hmeasure using hN
  have hcov : D⊆⋃ y : D,O y := fun y hy => mem_iUnion_of_mem ⟨y,hy⟩ (hyO ⟨y,hy⟩)
  obtain ⟨J,hJ,hDJ⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover O hO hcov
  have heq : (Measure.map π σ).restrict D=((n : ℝ≥0∞) • τ).restrict D :=
    Measure.restrict_congr_mono hDJ
      ((Measure.restrict_biUnion_congr hJ).mpr (fun y _ => hmeasure y))
  rw [Measure.restrict_smul] at heq
  unfold normalizedCoverMeasure
  rw [Measure.restrict_smul,heq,smul_smul,
    ENNReal.inv_mul_cancel (by exact_mod_cast Nat.ne_of_gt hn) (ENNReal.natCast_ne_top n),one_smul]

#print axioms exists_finite_cover_volume_neighborhood
#print axioms normalizedCoverMeasure_restrict_eq
end KnotHolonomy.ContractRevision20261110.FiniteCoverLocalMeasure
