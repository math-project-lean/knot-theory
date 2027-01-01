import SC25BoundaryReadback
import SC25BoundaryClockInjectivity
import SC25OriginalThreeCube

/-! The original outward boundary normalization uniquely determines the
actual relative top class. Auxiliary comparison witnesses are identified
with that retained class before any integral evaluation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : T2Space (SC01.Filled x d n) := capFilled_t2Space x d n
local instance : ChartedSpace PD06.Raw3 (GC01.actualBoundary x d n hn) :=
  GC01.actualBoundaryChartedSpace x d n hn

def outwardBoundaryReadAt (p : GC01.actualBoundary x d n hn)
    (z : PD05.supportH 4 (range (GC01.inclusion (GC01.actualBoundary x d n hn) true))) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ f : C(PD04.V 3,GC01.actualBoundary x d n hn),
    f 0 = p ∧
    (∀ y, chartAt PD06.Raw3 p (f y) = chartAt PD06.Raw3 p p + r • PD06.tanCube y) ∧
    ∃ T : Set (GC01.ActualAuxiliaryDouble x d n hn),
      p.val ∈ interior (GC01.inclusion (GC01.actualBoundary x d n hn) true ⁻¹' T) ∧
      PD06.physicalBoundaryCubeRead x d n hn p f T
        (PD06.signInteger (SC09.outwardBoundarySign x d n hn p (chartAt PD06.Raw3 p p))) z

theorem original_outwardBoundaryReadAt (p : GC01.actualBoundary x d n hn) :
    outwardBoundaryReadAt x d n hn p
      ((PD06.absoluteRestriction (GC01.ActualAuxiliaryDouble x d n hn) 4
        (range (GC01.inclusion (GC01.actualBoundary x d n hn) true))).hom
          (PD11.originalDoubleFundamentalClass x d n hn)) := by
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  obtain ⟨r,hr,f,G,hf,hclock,hbottom,W,hinside,hread⟩ :=
    (PD11.originalDoubleFundamentalClass_spec x d n hn).2.2.2.2 p
  exact ⟨r,hr,f,hf,hclock,W.T,hinside,hread⟩

theorem outwardBoundaryReadAt_local_eq
    (p : GC01.actualBoundary x d n hn)
    (z₁ z₂ : PD05.supportH 4 (range (GC01.inclusion (GC01.actualBoundary x d n hn) true)))
    (h₁ : outwardBoundaryReadAt x d n hn p z₁)
    (h₂ : outwardBoundaryReadAt x d n hn p z₂) :
    boundaryLocalRead x d n hn p ((PD06.clipToRelative x d n hn 4).hom z₁) =
      boundaryLocalRead x d n hn p ((PD06.clipToRelative x d n hn 4).hom z₂) := by
  obtain ⟨r₁,hr₁,f₁,hf₁,hc₁,T₁,hi₁,hread₁⟩ := h₁
  obtain ⟨r₂,hr₂,f₂,hf₂,hc₂,T₂,hi₂,hread₂⟩ := h₂
  have ha₁ := boundaryClock_avoids (chartAt PD06.Raw3 p) p f₁ r₁ hr₁.ne' hc₁
  have ha₂ := boundaryClock_avoids (chartAt PD06.Raw3 p) p f₂ r₂ hr₂.ne' hc₂
  rw [physicalBoundaryCubeRead_local x d n hn p f₁ ha₁ T₁ hi₁ _ z₁ hread₁
      originalThreeCycle originalThreeCycle_chain,
    physicalBoundaryCubeRead_local x d n hn p f₂ ha₂ T₂ hi₂ _ z₂ hread₂
      originalThreeCycle originalThreeCycle_chain]
  have hm := boundaryClock_localMap_eq (chartAt PD06.Raw3 p) p (mem_chart_source _ p)
    f₁ f₂ hf₁ hf₂ r₁ r₂ hr₁ hr₂ hc₁ hc₂
  rw [hm]

theorem originalBoundarySignInteger_ne_zero (p : GC01.actualBoundary x d n hn) :
    PD06.signInteger (SC09.outwardBoundarySign x d n hn p (chartAt PD06.Raw3 p p)) ≠ 0 := by
  unfold PD06.signInteger
  split <;> norm_num

theorem outwardBoundaryReadAt_local_ne_zero
    (hthree : (DG01.RationalCap.integerToRationalRelativeH
      ({0}ᶜ : Set (PD04.V 3)) 3).hom originalThreeClass ≠ 0)
    (p : GC01.actualBoundary x d n hn)
    (z : PD05.supportH 4 (range (GC01.inclusion (GC01.actualBoundary x d n hn) true)))
    (h : outwardBoundaryReadAt x d n hn p z) :
    boundaryLocalRead x d n hn p ((PD06.clipToRelative x d n hn 4).hom z) ≠ 0 := by
  obtain ⟨r,hr,f,hf,hc,T,hi,hread⟩ := h
  have ha := boundaryClock_avoids (chartAt PD06.Raw3 p) p f r hr.ne' hc
  rw [physicalBoundaryCubeRead_local x d n hn p f ha T hi _ z hread
    originalThreeCycle originalThreeCycle_chain]
  change (DG01.RationalCap.integerToRationalRelativeH {p}ᶜ 3).hom
      (integralRelativeHomologyMap 3 f ha
        (PD06.signInteger (SC09.outwardBoundarySign x d n hn p (chartAt PD06.Raw3 p p)) •
          originalThreeClass)) ≠ 0
  rw [rationalImageClass_natural]
  have hinj := boundaryClock_rational_injective 3 (chartAt PD06.Raw3 p) p
    (mem_chart_source _ p) f hf r hr hc
  intro hz
  have hzero := hinj (hz.trans (map_zero
    (HomologicalComplex.homologyMap (DG01.RationalCap.qSubsetMap f ha) 3).hom).symm)
  have hs := map_zsmul (DG01.RationalCap.integerToRationalRelativeH
    ({0}ᶜ : Set (PD04.V 3)) 3).hom
      (PD06.signInteger (SC09.outwardBoundarySign x d n hn p (chartAt PD06.Raw3 p p)))
      originalThreeClass
  let Q := ((DG01.RationalCap.qSubsetPair ({0}ᶜ : Set (PD04.V 3))).chainComplex DG01.coeff).homology 3
  let v : Q := (DG01.RationalCap.integerToRationalRelativeH
    ({0}ᶜ : Set (PD04.V 3)) 3).hom originalThreeClass
  let β := PD06.signInteger (SC09.outwardBoundarySign x d n hn p (chartAt PD06.Raw3 p p))
  have hv : v ≠ 0 := hthree
  have hβv : β • v = 0 := hs.symm.trans hzero
  have hrat : (β : ℚ) • v = 0 := by
    simpa only [Int.cast_smul_eq_zsmul] using hβv
  exact hv ((smul_eq_zero.mp hrat).resolve_left
    (Int.cast_ne_zero.mpr (originalBoundarySignInteger_ne_zero x d n hn p)))

theorem outwardBoundaryReadAt_clip_unique
    (hthree : (DG01.RationalCap.integerToRationalRelativeH
      ({0}ᶜ : Set (PD04.V 3)) 3).hom originalThreeClass ≠ 0)
    (p : GC01.actualBoundary x d n hn)
    (z₁ z₂ : PD05.supportH 4 (range (GC01.inclusion (GC01.actualBoundary x d n hn) true)))
    (h₁ : outwardBoundaryReadAt x d n hn p z₁)
    (h₂ : outwardBoundaryReadAt x d n hn p z₂) :
    (PD06.clipToRelative x d n hn 4).hom z₁ = (PD06.clipToRelative x d n hn 4).hom z₂ :=
  rationalTopHomology_local_injective x d n hn (boundaryLocalRead x d n hn p)
    ((PD06.clipToRelative x d n hn 4).hom z₁)
    (outwardBoundaryReadAt_local_ne_zero x d n hn hthree p z₁ h₁)
    (outwardBoundaryReadAt_local_eq x d n hn p z₁ z₂ h₁ h₂)

theorem original_clip_eq_of_outward
    (hthree : (DG01.RationalCap.integerToRationalRelativeH
      ({0}ᶜ : Set (PD04.V 3)) 3).hom originalThreeClass ≠ 0)
    (z : PD05.supportH 4 (range (GC01.inclusion (GC01.actualBoundary x d n hn) true)))
    (h : outwardBoundaryReadAt x d n hn (GC11.originalBoundaryAxisPoint x d n hn) z) :
    rationalFundamental x d n hn = (PD06.clipToRelative x d n hn 4).hom z := by
  rw [rationalFundamental_clip]
  exact outwardBoundaryReadAt_clip_unique x d n hn hthree
    (GC11.originalBoundaryAxisPoint x d n hn) _ z
    (original_outwardBoundaryReadAt x d n hn _) h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
