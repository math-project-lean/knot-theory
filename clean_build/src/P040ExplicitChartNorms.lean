import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalPlaneCubePrimitive
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PrimitiveSignedPhysicalLeaf
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05EuclideanOverlapCoordinates
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere.ExplicitNorm
open PD04 PD05
variable {Y E F : Type} [TopologicalSpace Y] [T1Space Y]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedSpace ℝ E] [NormedSpace ℝ F]

def linearZeroAvoid (J : E ≃L[ℝ] F) : MapsTo (J : C(E,F)) ({(0:E)}ᶜ) ({(0:F)}ᶜ) :=
 fun _ hv h => hv (J.injective (h.trans (map_zero J).symm))

/-- Postcomposing the actual chart by a linear equivalence commutes with
its literal integral normalization at zero. -/
theorem physicalChartToZero_linear (n : ℕ) (e : OpenPartialHomeomorph Y E)
 (p : Y) (hp : p ∈ e.source) (J : E ≃L[ℝ] F) (a : integralLocalHomology n p) :
 physicalChartToZero n (convertChartModel J e) p ⟨hp,trivial⟩ a =
  integralRelativeHomologyMap n (J:C(E,F)) (linearZeroAvoid J)
    (physicalChartToZero n e p hp a) := by
 let u := (integralLocalHomologyOpenPartialHomeomorphIso n e p hp).hom.hom a
 have hJp : MapsTo (J:C(E,F)) ({e p}ᶜ) ({J (e p)}ᶜ) :=
  fun _ hv h => hv (J.injective h)
 have ht := congrArg (fun I => I.hom.hom a)
  (integralLocalHomologyOpenPartialHomeomorphIso_trans n e J.toHomeomorph.toOpenPartialHomeomorph p hp trivial)
 have he : (integralLocalHomologyOpenPartialHomeomorphIso n (convertChartModel J e) p ⟨hp,trivial⟩).hom.hom a =
   integralRelativeHomologyMap n (J:C(E,F)) hJp u := by
  exact ht.trans (congrArg (fun f => f u) (globalHomeo_localMap n J.toHomeomorph (e p) trivial))
 rw [physicalChartToZero_readback,he,physicalChartToZero_readback]
 change shiftZ n (J (e p)) 0 (integralRelativeHomologyMap n (J:C(E,F)) hJp u) =
  integralRelativeHomologyMap n (J:C(E,F)) (linearZeroAvoid J) (shiftZ n (e p) 0 u)
 let f1 : C(E,F) := (shift (J (e p)) (0:F) : C(F,F)).comp (J:C(E,F))
 let f2 : C(E,F) := (J:C(E,F)).comp (shift (e p) (0:E) : C(E,E))
 have h12 : f1 = f2 := by
  ext v
  change J v + (0 - J (e p)) = J (v + (0 - e p))
  rw [map_add,map_sub,map_zero]
 have c1 := integralRelativeHomologyMap_comp n (J:C(E,F)) (shift (J (e p)) (0:F) : C(F,F))
  hJp (shift_avoids (J (e p)) 0)
 have c2 := integralRelativeHomologyMap_comp n (shift (e p) (0:E) : C(E,E)) (J:C(E,F))
  (shift_avoids (e p) 0) (linearZeroAvoid J)
 have congrMap {f g : C(E,F)} (h : f = g) (hf : MapsTo f ({e p}ᶜ) ({(0:F)}ᶜ))
   (hg : MapsTo g ({e p}ᶜ) ({(0:F)}ᶜ)) :
   integralRelativeHomologyMap n f hf = integralRelativeHomologyMap n g hg := by
  subst g
  rfl
 exact (LinearMap.congr_fun c1 u).symm.trans
  ((LinearMap.congr_fun (congrMap h12 _ _) u).trans (LinearMap.congr_fun c2 u))

theorem physicalChart_positive_of_linear (n : ℕ) (e : OpenPartialHomeomorph Y E)
 (p : Y) (hp : p ∈ e.source) (J : E ≃L[ℝ] F) (a : integralLocalHomology n p)
 (μ : integralLocalHomology n (0:E)) (ν : integralLocalHomology n (0:F))
 (ha : physicalChartToZero n e p hp a = μ)
 (hμ : integralRelativeHomologyMap n (J:C(E,F)) (linearZeroAvoid J) μ = ν) :
 physicalChartToZero n (convertChartModel J e) p ⟨hp,trivial⟩ a = ν :=
 (physicalChartToZero_linear n e p hp J a).trans
  ((congrArg (integralRelativeHomologyMap n (J:C(E,F)) (linearZeroAvoid J)) ha).trans hμ)

theorem isometry_relativeMap_eq (n : ℕ) (L : E ≃ₗᵢ[ℝ] F)
 (h : MapsTo (L.toHomeomorph:C(E,F)) ({(0:E)}ᶜ) ({(0:F)}ᶜ))
 (a : integralLocalHomology n (0:E)) :
 integralRelativeHomologyMap n (L.toContinuousLinearEquiv:C(E,F)) (linearZeroAvoid L.toContinuousLinearEquiv) a =
 integralRelativeHomologyMap n (L.toHomeomorph:C(E,F)) h a := rfl

#print axioms physicalChartToZero_linear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere.ExplicitNorm

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
open KnotHolonomy.Handoff20261011.IntegralHurewiczChartCoherence
variable {X V : Type} [tx : TopologicalSpace X] [t2 : T2Space X] [nv : NormedAddCommGroup V]

theorem chartZeroImageZ_normedSpace_irrel (N₁ N₂ : NormedSpace ℝ V) (P : ProperSpace V)
 (k : ℕ) (e : OpenPartialHomeomorph X V) (p : X) (hp : p ∈ e.source)
 (a : integralSingularHomology k X) :
 @chartZeroImageZ X V tx t2 nv N₁ P k e p hp a =
 @chartZeroImageZ X V tx t2 nv N₂ P k e p hp a := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
