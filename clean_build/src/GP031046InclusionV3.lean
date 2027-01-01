import GP031046ManifoldV4
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ,V)

section
variable {N X : Type*} [TopologicalSpace N] [TopologicalSpace X]
    [ChartedSpace V N] [ChartedSpace V X] [IsManifold I4 ∞ N] [IsManifold I4 ∞ X]
    {f : N → X} (hf : IsOpenEmbedding f)
    (hc : ∀ a : N, (chartAt V a).lift_openEmbedding hf ∈ atlas V X)
include hc

theorem pieceInclusion_contMDiff : ContMDiff I4 I4 ∞ f := by
  intro a
  let A := chartAt V a
  let L := A.lift_openEmbedding hf
  have hm : L ∈ IsManifold.maximalAtlas I4 ∞ X := IsManifold.subset_maximalAtlas (hc a)
  have ha : a ∈ A.source := mem_chart_source V a
  have ht : A a ∈ L.target := by
    rw [OpenPartialHomeomorph.lift_openEmbedding_target]
    exact A.map_source ha
  have hs : ContMDiffAt I4 I4 ∞ (L.symm ∘ A) a :=
    (contMDiffAt_symm_of_mem_maximalAtlas hm ht).comp a
      (contMDiffOn_chart.contMDiffAt (A.open_source.mem_nhds ha))
  apply hs.congr_of_eventuallyEq
  filter_upwards [A.open_source.mem_nhds ha] with z hz
  change f z = L.symm (A z)
  rw [OpenPartialHomeomorph.lift_openEmbedding_symm,Function.comp_apply,A.left_inv hz]

def pieceImage : TopologicalSpace.Opens X := ⟨range f,hf.isOpen_range⟩

def pieceImageEquiv : N ≃ pieceImage hf := Equiv.ofInjective f hf.injective

theorem pieceInverse_contMDiff : ContMDiff I4 I4 ∞ (pieceImageEquiv hf).symm := by
  intro r
  let a := (pieceImageEquiv hf).symm r
  let A := chartAt V a
  let L := A.lift_openEmbedding hf
  have hm : L ∈ IsManifold.maximalAtlas I4 ∞ X := IsManifold.subset_maximalAtlas (hc a)
  have ha : a ∈ A.source := mem_chart_source V a
  have hr : f a = r.val := congrArg Subtype.val ((pieceImageEquiv hf).apply_symm_apply r)
  have hL : r.val ∈ L.source := ⟨a,ha,hr⟩
  have hLa : L r.val = A a := by rw [←hr,OpenPartialHomeomorph.lift_openEmbedding_apply]
  have ht : L r.val ∈ A.target := hLa ▸ A.map_source ha
  have hs : ContMDiffAt I4 I4 ∞ (A.symm ∘ L) r.val :=
    (contMDiffOn_chart_symm.contMDiffAt (A.open_target.mem_nhds ht)).comp r.val
      (contMDiffAt_of_mem_maximalAtlas hm hL)
  have hs' : ContMDiffAt I4 I4 ∞ (fun z : pieceImage hf => A.symm (L z.val)) r :=
    contMDiffAt_subtype_iff.mpr hs
  apply hs'.congr_of_eventuallyEq
  have hO : {z : pieceImage hf | z.val ∈ L.source} ∈ 𝓝 r :=
    (L.open_source.preimage continuous_subtype_val).mem_nhds hL
  filter_upwards [hO] with z hz
  obtain ⟨v,hv,hvz⟩ := hz
  have hvz' : pieceImageEquiv hf v = z := Subtype.ext hvz
  change (pieceImageEquiv hf).symm z = A.symm (L z.val)
  rw [←hvz',Equiv.symm_apply_apply]
  change v = A.symm (L (f v))
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply,A.left_inv hv]

/-- A chart-lift inclusion is a smooth diffeomorphism onto its actual open range. -/
def pieceInclusionDiffeomorph : Diffeomorph I4 I4 N (pieceImage hf) ∞ where
  toEquiv := pieceImageEquiv hf
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp (pieceInclusion_contMDiff hf hc)
  contMDiff_invFun := pieceInverse_contMDiff hf hc

end
#print axioms pieceInclusionDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
