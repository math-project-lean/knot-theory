import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Full
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Regular
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Transport
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Inverse

/-!
Literal mixed full/retained chart transport. The old native cover coefficients
are read in their three true-speed frame slots and then extended to the
entire actual cotangent map using the proved frame expansion.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Mixed
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone CompatibleCover
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open BoundaryI01Atlas BoundaryFullCore

abbrev E3 := BoundaryI01Atlas.E3

theorem nativeScalar_overlap {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (x : nativeTubeSourceOpen K) :
    cover u x.val 0 = gaugeLinear (killingGauge ell x.val.2)
      ((regular u).1 (nativeTubeCoveredParam K n x)) := by
  rw [core_overlap u x]
  rfl

theorem nativeCovector_overlap {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    fullCovectorCLM K x.val (cover u x.val) (nativeTubeSourceDerivativeEquiv K x v) =
      gaugeLinear (killingGauge ell x.val.2)
        ((regular u).2 (nativeTubeCoveredParam K n x)
          (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x v)) := by
  let L := (fullCovectorCLM K x.val (cover u x.val)).comp
    (nativeTubeSourceDerivativeEquiv K x).toContinuousLinearMap
  let R := (gaugeIsometry (killingGauge ell x.val.2)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((regular u).2 (nativeTubeCoveredParam K n x)).comp
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x))
  have hf : ∀ i : Fin 3, L (nativeTubeCartesianFrame K x i) = R (nativeTubeCartesianFrame K x i) := by
    intro i
    change fullCovectorCLM K x.val (cover u x.val)
      (nativeTubeSourceDerivativeEquiv K x (nativeTubeCartesianFrame K x i)) = _
    rw [nativeTubeFullCartesianFrame_restrict, fullCovectorCLM_frame, core_overlap u x]
    fin_cases i <;> rfl
  change L v = R v
  rw [← nativeTubeCartesianFrame_expansion K x v]
  simp only [map_add, map_smul, hf]

def mixedSourcePoint (K : Representative) (n : ℕ) (s : Circle) (p : Complement K)
    (x : E3) (hx : x ∈ mixedDomain K n s p) : nativeTubeSourceOpen K :=
  ⟨(fullChart s).symm x, hx.1.1.2, hx.1.2⟩

theorem mixed_points (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (p : Complement K) (x : E3) (hx : x ∈ mixedDomain K n s p) :
    (regularChart K p).symm ((fullRegularArrow K n hn s p).toFun x) =
      nativeTubeCoveredParam K n (mixedSourcePoint K n s p x hx) := by
  apply Subtype.ext
  exact (fullRegularArrow K n hn s p).projection x hx

/-- A local lift, totalized by an actual fixed punctured point only outside
the valid domain. All derivative statements below are on the genuine overlap. -/
def chartPuncturedLift (K : Representative) (s : Circle) (x0 : nativeTubeSourceOpen K)
    (z : E3) : nativeTubeSourceOpen K := by
  classical
  exact if hz : (fullChart s).symm z ∈ nativeTubeSourceOpen K then
    ⟨(fullChart s).symm z,hz⟩ else x0

theorem chartPuncturedLift_coe (K : Representative) (s : Circle)
    (x0 : nativeTubeSourceOpen K) (z : E3)
    (hz : (fullChart s).symm z ∈ nativeTubeSourceOpen K) :
    (chartPuncturedLift K s x0 z).val = (fullChart s).symm z := by
  simp only [chartPuncturedLift, dif_pos hz]

theorem mixedLift_eventually (K : Representative) (n : ℕ) (s : Circle)
    (p : Complement K) (x0 : nativeTubeSourceOpen K)
    (x : E3) (hx : x ∈ mixedDomain K n s p) :
    (fun z => (chartPuncturedLift K s x0 z).val) =ᶠ[𝓝 x] (fullChart s).symm :=
  Filter.eventuallyEq_of_mem ((mixedDomain_open K n s p).mem_nhds hx)
    (fun z hz => chartPuncturedLift_coe K s x0 z ⟨hz.1.1.2,hz.1.2⟩)

theorem mixedLift_contMDiffAt (K : Representative) (n : ℕ) (s : Circle)
    (p : Complement K) (x0 : nativeTubeSourceOpen K)
    (x : E3) (hx : x ∈ mixedDomain K n s p) :
    ContMDiffAt 𝓘(ℝ,E3) sourceModel ∞ (chartPuncturedLift K s x0) x := by
  apply (ContMDiffAt.subtypeVal_comp_iff (I := 𝓘(ℝ,E3)) (I' := sourceModel)
    (nativeTubeSourceOpen K) (chartPuncturedLift K s x0) x).mp
  exact ((fullChart_symm_contMDiffOn s).contMDiffAt
    ((fullChart s).open_target.mem_nhds hx.1.1.1)).congr_of_eventuallyEq
      (mixedLift_eventually K n s p x0 x hx)

theorem mixedLift_tangentMap (K : Representative) (n : ℕ) (s : Circle)
    (p : Complement K) (x0 : nativeTubeSourceOpen K)
    (x : E3) (hx : x ∈ mixedDomain K n s p) (w : E3) :
    tangentMap sourceModel sourceModel (Subtype.val : nativeTubeSourceOpen K → Source)
      (tangentMap 𝓘(ℝ,E3) sourceModel (chartPuncturedLift K s x0)
        (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ : TangentBundle 𝓘(ℝ,E3) E3)) =
    tangentMap 𝓘(ℝ,E3) sourceModel (fullChart s).symm
        (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ : TangentBundle 𝓘(ℝ,E3) E3) := by
  let z : TangentBundle 𝓘(ℝ,E3) E3 :=
    ⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩
  have hl := (mixedLift_contMDiffAt K n s p x0 x hx).mdifferentiableAt (by simp)
  have hv := (contMDiff_subtype_val (I := sourceModel) (U := nativeTubeSourceOpen K)
    (n := ∞) (chartPuncturedLift K s x0 x)).mdifferentiableAt (by simp)
  have h := tangentMapWithin_congr (I := 𝓘(ℝ,E3)) (I' := sourceModel)
    (s := mixedDomain K n s p)
    (f := (Subtype.val : nativeTubeSourceOpen K → Source) ∘ chartPuncturedLift K s x0)
    (f₁ := (fullChart s).symm)
    (fun y hy => chartPuncturedLift_coe K s x0 y ⟨hy.1.1.2,hy.1.2⟩) z hx
  have ht : tangentMap 𝓘(ℝ,E3) sourceModel
      ((Subtype.val : nativeTubeSourceOpen K → Source) ∘ chartPuncturedLift K s x0) z =
      tangentMap 𝓘(ℝ,E3) sourceModel (fullChart s).symm z := by
    simpa only [tangentMapWithin, tangentMap, z,
      mfderivWithin_of_isOpen (mixedDomain_open K n s p) hx] using h
  rw [tangentMap_comp_at z hv hl] at ht
  exact ht

theorem mixedTarget_tangentMap (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (p : Complement K) (x0 : nativeTubeSourceOpen K)
    (x : E3) (hx : x ∈ mixedDomain K n s p) (w : E3) :
    tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart K p).symm
      (⟨(fullRegularArrow K n hn s p).toFun x,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((fullRegularArrow K n hn s p).toFun x)).symm
          (arrowDerivative (fullRegularArrow K n hn s p) x w)⟩ : TangentBundle 𝓘(ℝ,E3) E3) =
    tangentMap sourceModel (𝓡 3) (nativeTubeCoveredParam K n)
      (tangentMap 𝓘(ℝ,E3) sourceModel (chartPuncturedLift K s x0)
        (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ : TangentBundle 𝓘(ℝ,E3) E3)) := by
  let a := fullRegularArrow K n hn s p
  let z : TangentBundle 𝓘(ℝ,E3) E3 :=
    ⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩
  have htarget : a.toFun x ∈ (regularChart K p).target := a.mapsTo hx
  have hr : MDifferentiableAt 𝓘(ℝ,E3) (𝓡 3) (regularChart K p).symm (a.toFun x) :=
    ((regularChartPartial K p).contMDiffOn_invFun.contMDiffAt
      ((regularChart K p).open_target.mem_nhds htarget)).mdifferentiableAt (by simp)
  have ha := (a.localDiffeomorph x hx).mdifferentiableAt (by simp)
  have hl := (mixedLift_contMDiffAt K n s p x0 x hx).mdifferentiableAt (by simp)
  have hc := (nativeTubeCoveredParam_contMDiff K n (chartPuncturedLift K s x0 x)).mdifferentiableAt (by simp)
  have he : EqOn ((regularChart K p).symm ∘ a.toFun)
      (nativeTubeCoveredParam K n ∘ chartPuncturedLift K s x0) (mixedDomain K n s p) := by
    intro y hy
    change (regularChart K p).symm (a.toFun y) =
      nativeTubeCoveredParam K n (chartPuncturedLift K s x0 y)
    rw [mixed_points K n hn s p y hy]
    congr 1
    apply Subtype.ext
    exact (chartPuncturedLift_coe K s x0 y ⟨hy.1.1.2,hy.1.2⟩).symm
  have h := tangentMapWithin_congr (I := 𝓘(ℝ,E3)) (I' := (𝓡 3)) he z hx
  have ht : tangentMap 𝓘(ℝ,E3) (𝓡 3) ((regularChart K p).symm ∘ a.toFun) z =
      tangentMap 𝓘(ℝ,E3) (𝓡 3) (nativeTubeCoveredParam K n ∘ chartPuncturedLift K s x0) z := by
    simpa only [tangentMapWithin, tangentMap, z,
      mfderivWithin_of_isOpen (mixedDomain_open K n s p) hx] using h
  rw [tangentMap_comp_at z hr ha, tangentMap_comp_at z hc hl] at ht
  change tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart K p).symm
      (tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun z) = _ at ht
  rw [show tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun z = _ from
    BoundaryI01Regular.coordinateTangentMap_arrow a hx w] at ht
  exact ht

theorem mixedScalar_pullback {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (hn : n ≠ 0) (s : Circle) (p : Complement K)
    (x : E3) (hx : x ∈ mixedDomain K n s p) :
    BoundaryI01Full.fullScalar u s x =
      gaugeLinear (killingGauge ell ((fullChart s).symm x).2)
        (BoundaryI01Regular.regularScalar u p ((fullRegularArrow K n hn s p).toFun x)) := by
  have h := nativeScalar_overlap u (mixedSourcePoint K n s p x hx)
  change cover u ((fullChart s).symm x) 0 =
    gaugeLinear (killingGauge ell ((fullChart s).symm x).2)
      ((regular u).1 ((regularChart K p).symm ((fullRegularArrow K n hn s p).toFun x)))
  rw [mixed_points K n hn s p x hx]
  exact h

theorem mixedCovector_pullback {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (hn : n ≠ 0) (s : Circle) (p : Complement K)
    (x : E3) (hx : x ∈ mixedDomain K n s p) :
    BoundaryI01Full.fullCovector u s x =
      (BoundaryI01Transport.colourMap (killingGauge ell ((fullChart s).symm x).2)).comp
        ((BoundaryI01Regular.regularCovector u p ((fullRegularArrow K n hn s p).toFun x)).comp
          (arrowDerivative (fullRegularArrow K n hn s p) x).toContinuousLinearMap) := by
  let x0 := mixedSourcePoint K n s p x hx
  let xp := chartPuncturedLift K s x0 x
  ext w
  have hl := congrArg (fun z : TangentBundle sourceModel Source =>
    fullCovectorCLM K z.proj (cover u z.proj) z.2)
    (mixedLift_tangentMap K n s p x0 x hx w)
  have ht := congrArg (fun z : TangentBundle (𝓡 3) (Complement K) =>
    (regular u).2 z.proj z.2)
    (mixedTarget_tangentMap K n hn s p x0 x hx w)
  have hp : xp.val = (fullChart s).symm x :=
    chartPuncturedLift_coe K s x0 x ⟨hx.1.1.2,hx.1.2⟩
  calc
    BoundaryI01Full.fullCovector u s x w =
        fullCovectorCLM K xp.val (cover u xp.val)
          (nativeTubeSourceDerivativeEquiv K xp
            (mfderiv 𝓘(ℝ,E3) sourceModel (chartPuncturedLift K s x0) x
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))) := hl.symm
    _ = gaugeLinear (killingGauge ell xp.val.2)
        ((regular u).2 (nativeTubeCoveredParam K n xp)
          (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) xp
            (mfderiv 𝓘(ℝ,E3) sourceModel (chartPuncturedLift K s x0) x
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)))) :=
      nativeCovector_overlap u xp _
    _ = gaugeLinear (killingGauge ell ((fullChart s).symm x).2)
        (BoundaryI01Regular.regularCovector u p ((fullRegularArrow K n hn s p).toFun x)
          (arrowDerivative (fullRegularArrow K n hn s p) x w)) := by
      rw [hp]
      exact congrArg (gaugeLinear (killingGauge ell ((fullChart s).symm x).2)) ht.symm

theorem mixedCoefficients_outward {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (hn : n ≠ 0) (s : Circle) (p : Complement K)
    (x : E3) (hx : x ∈ mixedDomain K n s p) :
    BoundaryI01Regular.regularCoefficients u p ((fullRegularArrow K n hn s p).toFun x) =
      BoundaryI01Transport.pairTransport (killingGauge ell ((fullChart s).symm x).2)⁻¹
        (arrowDerivative (fullRegularArrow K n hn s p) x)
        (BoundaryI01Full.fullCoefficients u s x) := by
  apply Prod.ext
  · change BoundaryI01Regular.regularScalar u p ((fullRegularArrow K n hn s p).toFun x) =
      gaugeLinear (killingGauge ell ((fullChart s).symm x).2)⁻¹
        (BoundaryI01Full.fullScalar u s x)
    rw [mixedScalar_pullback u hn s p x hx, ← gaugeLinear_mul, inv_mul_cancel, gaugeLinear_one]
  · ext v
    change BoundaryI01Regular.regularCovector u p ((fullRegularArrow K n hn s p).toFun x) v =
      gaugeLinear (killingGauge ell ((fullChart s).symm x).2)⁻¹
        (BoundaryI01Full.fullCovector u s x
          ((arrowDerivative (fullRegularArrow K n hn s p) x).symm v))
    rw [mixedCovector_pullback u hn s p x hx]
    change BoundaryI01Regular.regularCovector u p ((fullRegularArrow K n hn s p).toFun x) v =
      gaugeLinear (killingGauge ell ((fullChart s).symm x).2)⁻¹
        (gaugeLinear (killingGauge ell ((fullChart s).symm x).2)
          (BoundaryI01Regular.regularCovector u p ((fullRegularArrow K n hn s p).toFun x)
            ((arrowDerivative (fullRegularArrow K n hn s p) x)
              ((arrowDerivative (fullRegularArrow K n hn s p) x).symm v))))
    rw [ContinuousLinearEquiv.apply_symm_apply, ← gaugeLinear_mul, inv_mul_cancel, gaugeLinear_one]

theorem mixedCoefficients_inward {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (hn : n ≠ 0) (s : Circle) (p : Complement K)
    (x₀ : E3) (hx₀ : x₀ ∈ (fullRegularArrow K n hn s p).domain)
    (y : E3) (hy : y ∈ (inverseArrowAt (fullRegularArrow K n hn s p) x₀ hx₀).domain) :
    BoundaryI01Full.fullCoefficients u s
      ((inverseArrowAt (fullRegularArrow K n hn s p) x₀ hx₀).toFun y) =
      BoundaryI01Transport.pairTransport
        (killingGauge ell ((fullChart s).symm
          ((inverseArrowAt (fullRegularArrow K n hn s p) x₀ hx₀).toFun y)).2)
        (arrowDerivative (inverseArrowAt (fullRegularArrow K n hn s p) x₀ hx₀) y)
        (BoundaryI01Regular.regularCoefficients u p y) := by
  let a := fullRegularArrow K n hn s p
  let b := inverseArrowAt a x₀ hx₀
  have hx := BoundaryI01Inverse.inverseArrowAt_mapsTo_original a x₀ hx₀ hy
  have he := BoundaryI01Inverse.inverseArrowAt_rightInv a x₀ hx₀ hy
  have hd := BoundaryI01Inverse.inverseArrowAt_derivative a x₀ hx₀ hy
  have h := mixedCoefficients_outward u hn s p (b.toFun y) hx
  rw [he] at h
  have hi := BoundaryI01Transport.pairTransport_inverse
    (killingGauge ell ((fullChart s).symm (b.toFun y)).2)⁻¹
    (arrowDerivative a (b.toFun y)) (BoundaryI01Full.fullCoefficients u s (b.toFun y))
  rw [← h, inv_inv, hd] at hi
  simpa only [ContinuousLinearEquiv.symm_symm] using hi.symm

end KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Mixed
