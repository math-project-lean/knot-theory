import Outgoing1096RestrictAPI
noncomputable section
open Set Filter MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
variable {A B:Type*} [MeasurableSpace A] [MeasurableSpace B]
theorem ae1096_restrict_map {mu:Measure A} {f:A→B} (hf:AEMeasurable f mu)
 {s:Set B} (hs:MeasurableSet s):
 (Measure.map f mu).restrict s=Measure.map f (mu.restrict (f⁻¹' s)) :=by
 have e:f=ᵐ[mu]hf.mk f:=hf.ae_eq_mk
 have pre:f⁻¹' s=ᵐ[mu](hf.mk f)⁻¹' s:=by
  filter_upwards [e] with x hx
  simp only [Set.mem_preimage,hx]
 have mr:=Measure.restrict_congr_set pre
 calc
  (Measure.map f mu).restrict s=(Measure.map (hf.mk f) mu).restrict s:=
   congrArg (fun nu:Measure B=>nu.restrict s) (Measure.map_congr e)
  _=Measure.map (hf.mk f) (mu.restrict ((hf.mk f)⁻¹' s)):=Measure.restrict_map hf.measurable_mk hs
  _=Measure.map (hf.mk f) (mu.restrict (f⁻¹' s)):=by rw [mr]
  _=Measure.map f (mu.restrict (f⁻¹' s)):=Measure.map_congr (ae_restrict_of_ae e.symm)
#print axioms ae1096_restrict_map
end KnotHolonomy.ContractRevision20261117.SourceForward0306
