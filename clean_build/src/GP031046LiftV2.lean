import GP031045RegisteredAxisReadbackV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ,V)

section
variable {N P X : Type*} [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace X]
    [ChartedSpace V N] [ChartedSpace V P] [IsManifold I4 ∞ N] [IsManifold I4 ∞ P]
    {f : N → X} {g : P → X} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (a : N) (b : P)

def liftedTransition : OpenPartialHomeomorph V V :=
  ((chartAt V a).lift_openEmbedding hf).symm.trans ((chartAt V b).lift_openEmbedding hg)

omit [IsManifold I4 ∞ N] [IsManifold I4 ∞ P] in
theorem liftedTransition_incident (z : V) (hz : z ∈ (liftedTransition hf hg a b).source) :
    z ∈ (chartAt V a).target ∧
    ∃ y ∈ (chartAt V b).source, f ((chartAt V a).symm z) = g y := by
  change z ∈ ((((chartAt V a).lift_openEmbedding hf).symm).trans
         ((chartAt V b).lift_openEmbedding hg)).source at hz
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.lift_openEmbedding_target,
    OpenPartialHomeomorph.lift_openEmbedding_symm,
    OpenPartialHomeomorph.lift_openEmbedding_source] at hz
  obtain ⟨ht,y,hy,eq⟩ := hz
  exact ⟨ht,y,hy,eq.symm⟩

omit [IsManifold I4 ∞ N] [IsManifold I4 ∞ P] in
theorem liftedTransition_value (z : V) {y : P}
    (hy : f ((chartAt V a).symm z) = g y) :
    liftedTransition hf hg a b z = chartAt V b y := by
  change ((chartAt V b).lift_openEmbedding hg) (((chartAt V a).lift_openEmbedding hf).symm z) = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_symm,Function.comp_apply,hy,
    OpenPartialHomeomorph.lift_openEmbedding_apply]

theorem liftedTransition_smooth
    (U : TopologicalSpace.Opens N) (R : U → P) (hR : ContMDiff I4 I4 ∞ R)
    (hmem : ∀ z ∈ (liftedTransition hf hg a b).source, (chartAt V a).symm z ∈ U)
    (hval : ∀ u : U, f u.val = g (R u)) :
    ContDiffOn ℝ ∞ (liftedTransition hf hg a b) (liftedTransition hf hg a b).source := by
  apply contMDiffOn_iff_contDiffOn.mp
  let S : TopologicalSpace.Opens V := ⟨_,(liftedTransition hf hg a b).open_source⟩
  let L : S → U := fun p => ⟨(chartAt V a).symm p.val,hmem p.val p.property⟩
  have hL : ContMDiff I4 I4 ∞ L := by
    apply (ContMDiff.subtypeVal_comp_iff U L).mp
    intro p
    change ContMDiffAt I4 I4 ∞ (fun z : S => (chartAt V a).symm z.val) p
    apply contMDiffAt_subtype_iff.mpr
    apply contMDiffOn_chart_symm.contMDiffAt
    exact (chartAt V a).open_target.mem_nhds (liftedTransition_incident hf hg a b p.val p.property).1
  have hRmem (p : S) : R (L p) ∈ (chartAt V b).source := by
    obtain ⟨_,y,hy,he⟩ := liftedTransition_incident hf hg a b p.val p.property
    have H : R (L p) = y := hg.injective ((hval (L p)).symm.trans he)
    rwa [H]
  intro z hz
  let p : S := ⟨z,hz⟩
  have Heq : (fun t : S => liftedTransition hf hg a b t.val) =
      (fun t : S => chartAt V b (R (L t))) := by
    funext t
    exact liftedTransition_value hf hg a b t.val (hval (L t))
  have hsmooth : ContMDiffAt I4 I4 ∞ (fun t : S => chartAt V b (R (L t))) p :=
    (contMDiffOn_chart.contMDiffAt ((chartAt V b).open_source.mem_nhds (hRmem p))).comp p ((hR.comp hL) p)
  rw [←Heq] at hsmooth
  exact (contMDiffAt_subtype_iff.mp hsmooth).contMDiffWithinAt

end
#print axioms liftedTransition_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
