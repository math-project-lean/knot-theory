import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26PhysicalGenerator
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)
  (x : OffAxisSource (G := G) nu C.chart)

/-- Action on an ACTUAL original physical fibre through the original chart
isometry. The eventual global initial point is not selected by this definition. -/
def originalFibreFiniteIsometry (k : ZMod nu) :
    Fiber E (coverPoint nu C.chart x) ≃ₗᵢ[ℝ] Fiber E (coverPoint nu C.chart x) :=
  ((C.fiberIsometry x).trans (originalFiniteIsometry E C k)).trans (C.fiberIsometry x).symm

theorem originalFibreFiniteIsometry_readback (k : ZMod nu)
    (a : Fiber E (coverPoint nu C.chart x)) :
    C.fiberIsometry x (originalFibreFiniteIsometry E C x k a) =
      originalFiniteIsometry E C k (C.fiberIsometry x a) := by
  simp only [originalFibreFiniteIsometry,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem originalFibreFiniteIsometry_zero (a : Fiber E (coverPoint nu C.chart x)) :
    originalFibreFiniteIsometry E C x 0 a = a := by
  apply (C.fiberIsometry x).injective
  rw [originalFibreFiniteIsometry_readback,originalFiniteIsometry_zero]
  rfl

theorem originalFibreFiniteIsometry_add (k l : ZMod nu)
    (a : Fiber E (coverPoint nu C.chart x)) :
    originalFibreFiniteIsometry E C x (k+l) a =
      originalFibreFiniteIsometry E C x k (originalFibreFiniteIsometry E C x l a) := by
  apply (C.fiberIsometry x).injective
  rw [originalFibreFiniteIsometry_readback,originalFibreFiniteIsometry_readback,
    originalFibreFiniteIsometry_readback,originalFiniteIsometry_add]

theorem originalFibreFiniteIsometry_order (a : Fiber E (coverPoint nu C.chart x)) :
    originalFibreFiniteIsometry E C x (nu : ZMod nu) a = a := by
  simp only [ZMod.natCast_self,originalFibreFiniteIsometry_zero]

theorem originalFibreFiniteIsometry_metric (k : ZMod nu)
    (a b : Fiber E (coverPoint nu C.chart x)) :
    inner ℝ (originalFibreFiniteIsometry E C x k a)
      (originalFibreFiniteIsometry E C x k b) = inner ℝ a b :=
  (originalFibreFiniteIsometry E C x k).inner_map_map a b

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFibreFiniteIsometry_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFibreFiniteIsometry_add
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFibreFiniteIsometry_order
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFibreFiniteIsometry_metric
