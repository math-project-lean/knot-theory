import Mathlib.MeasureTheory.Measure.Restrict

/-! Measure transport through an actual commuting square of embedded
pieces. This supplies only measure functoriality; the exact geometric
square and full preimage are discharged by the original-map callers. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043MeasureEmbeddingTransport
universe u v w z
variable {A : Type u} {B : Type v} {A0 : Type w} {B0 : Type z}
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace A0] [MeasurableSpace B0]

theorem map_comap_square (eA : A0→A) (eB : B0→B) (p : A→B) (q : A0→B0)
    (heA : MeasurableEmbedding eA) (heB : MeasurableEmbedding eB)
    (hp : Measurable p) (hq : Measurable q)
    (hcomm : eB∘q=p∘eA) (hpre : p⁻¹' range eB=range eA) (mu : Measure A) :
    Measure.map q (Measure.comap eA mu)=Measure.comap eB (Measure.map p mu) := by
  apply heB.map_injective
  rw [Measure.map_map heB.measurable hq,hcomm,
    ←Measure.map_map hp heA.measurable,heA.map_comap,
    heB.map_comap,Measure.restrict_map hp heB.measurableSet_range,hpre]

theorem normalized_map_comap_square (eA : A0→A) (eB : B0→B) (p : A→B) (q : A0→B0)
    (heA : MeasurableEmbedding eA) (heB : MeasurableEmbedding eB)
    (hp : Measurable p) (hq : Measurable q)
    (hcomm : eB∘q=p∘eA) (hpre : p⁻¹' range eB=range eA)
    (mu : Measure A) (c : ENNReal) :
    c • Measure.map q (Measure.comap eA mu)=Measure.comap eB (c • Measure.map p mu) := by
  rw [Measure.comap_smul,map_comap_square eA eB p q heA heB hp hq hcomm hpre]

#print axioms map_comap_square
#print axioms normalized_map_comap_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043MeasureEmbeddingTransport
