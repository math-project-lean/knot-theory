import DG11R1013JointV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold DifferentialGeometry.Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PD05 PD06 GC11
local notation "V" => Model 2
local notation "I2" => 𝓡 2
variable {Y Z:Type} [TopologicalSpace Y] [TopologicalSpace Z]
 [ChartedSpace V Y] [ChartedSpace V Z] [IsManifold I2 ∞ Y] [IsManifold I2 ∞ Z]
 [T2Space Y] [T2Space Z]

def sourceProductCorrection (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z)
 (p:Y) (q:Z) : (V×V)≃L[ℝ](V×V) :=
 (surfacePointCorrection O p).prodCongr (surfacePointCorrection P q)

def sourceProductChart (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z)
 (p:Y) (q:Z) : OpenPartialHomeomorph (Y×Z) (V×V) :=
 (surfacePointChart O p).prod (surfacePointChart P q)

theorem sourceProductChart_source (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z)
 (p:Y) (q:Z) : (p,q)∈(sourceProductChart O P p q).source :=
 ⟨surfacePointChart_source O p,surfacePointChart_source P q⟩

theorem sourceProductChart_readback (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z)
 (p:Y) (q:Z) (t:Y×Z) : sourceProductChart O P p q t =
 sourceProductCorrection O P p q ((chartAt V p) t.1,(chartAt V q) t.2) := rfl

/-- The correction is computed from the ORIGINAL physical two-dimensional
orientation coefficients, not an assumed sign of an arbitrary frame. -/
theorem sourceProductCorrection_positive (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z)
 (p:Y) (q:Z) :
 0<LinearMap.det (sourceProductCorrection O P p q).toLinearMap *
   (physicalSurfaceChartCoefficient O p p*physicalSurfaceChartCoefficient P q q) := by
 have he:(sourceProductCorrection O P p q).toLinearMap=
   LinearMap.prodMap (surfacePointCorrection O p).toLinearMap (surfacePointCorrection P q).toLinearMap:=by
   ext v <;> rfl
 rw [he,LinearMap.det_prodMap]
 have h:=mul_pos (surfacePointCorrection_pos O p) (surfacePointCorrection_pos P q)
 change 0<LinearMap.det (surfacePointCorrection O p).toLinearMap*physicalSurfaceChartCoefficient O p p *
   (LinearMap.det (surfacePointCorrection P q).toLinearMap*physicalSurfaceChartCoefficient P q q) at h
 nlinarith [h]

theorem same_sign_of_mul_pos (a b:ℝ) (h:0<a*b) : SignType.sign a=SignType.sign b := by
 rcases mul_pos_iff.mp h with h|h
 · rw [sign_pos h.1,sign_pos h.2]
 · rw [sign_neg h.1,sign_neg h.2]

theorem sourceProduct_puncture (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z)
 (p:Y) (q:Z) : MapsTo (sourceProductCorrection O P p q) ({(0:V×V)}ᶜ) ({(0:V×V)}ᶜ) :=
 fun _ hx h=>hx ((sourceProductCorrection O P p q).injective
   (h.trans (sourceProductCorrection O P p q).map_zero.symm))

theorem sourceProduct_relative_action (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z)
 (p:Y) (q:Z) :
 integralRelativeHomologyMap 4 (sourceProductCorrection O P p q:C(V×V,V×V)) (sourceProduct_puncture O P p q) =
 (SignType.sign (physicalSurfaceChartCoefficient O p p*physicalSurfaceChartCoefficient P q q):ℤ) • LinearMap.id := by
 have hd:Module.finrank ℝ (V×V)=4:=by simp [Model]
 have h:=integralRelativeHomologyMap_linearEquiv_eq_det_sign (sourceProductCorrection O P p q)
 rw [hd,same_sign_of_mul_pos _ _ (sourceProductCorrection_positive O P p q)] at h
 exact h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1013
