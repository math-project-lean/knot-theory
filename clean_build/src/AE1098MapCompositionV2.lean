import Original1097SameC0NormalizedSigma
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
variable {A B C:Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
theorem ae1098_map_comp {mu:Measure A} {f:A→B} {g:B→C}
 (hf:AEMeasurable f mu) (hg:AEMeasurable g (Measure.map f mu)):
 Measure.map g (Measure.map f mu)=Measure.map (g∘f) mu :=by
 have ce:g∘f=ᵐ[mu](hg.mk g)∘(hf.mk f):=by
  filter_upwards [ae_of_ae_map hf hg.ae_eq_mk,hf.ae_eq_mk] with x hx hx'
  change g (f x)=(hg.mk g) ((hf.mk f) x)
  rw [←hx']
  exact hx
 calc
  Measure.map g (Measure.map f mu)=Measure.map (hg.mk g) (Measure.map f mu):=Measure.map_congr hg.ae_eq_mk
  _=Measure.map (hg.mk g) (Measure.map (hf.mk f) mu):=congrArg (fun nu:Measure B=>Measure.map (hg.mk g) nu) (Measure.map_congr hf.ae_eq_mk)
  _=Measure.map ((hg.mk g)∘(hf.mk f)) mu:=Measure.map_map hg.measurable_mk hf.measurable_mk
  _=Measure.map (g∘f) mu:=Measure.map_congr ce.symm
#print axioms ae1098_map_comp
end KnotHolonomy.ContractRevision20261117.SourceForward0306
