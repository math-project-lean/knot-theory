import SC25CanonicalSeamUnit

/-! Auxiliary canonical comparison witness, carrying BOTH canonical point
positivity and the same original outward boundary-cube readback. It is
used only to establish equality to the retained PD11 class before evaluation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : ChartedSpace PD06.Raw3 (GC01.actualBoundary x d n hn) :=
  GC01.actualBoundaryChartedSpace x d n hn

open PD06 PD04 PD05 GC01 GC02 DG01.RationalCap SourceCapBranchedCarrier
open Function DifferentialGeometry.Topology
local notation "B" => actualBoundary x d n hn
local notation "Y" => ActualAuxiliaryDouble x d n hn
local notation "F" => range (inclusion (B) true)

theorem exists_canonicalOutwardComparison :
    letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
    let Gen := canonicalDoubleGenerators x d n hn
    let law := canonicalDoubleGenerators_laws x d n hn
    ∃ i : GC01.ActualAuxiliaryDouble x d n hn → GC01.ActualDoubleGenerator x d n hn,
      let a := fun q => PD05.convertChartModel GC01.tangentNormalSplit4.symm
        (PD05.signedNativePointChart (Gen (i q))
          (GC01.actualDoubleGeneratorCalibration x d n hn (i q) (Gen (i q) q))
          (law.2.1 (i q) (Gen (i q) q)))
      ∃ ac : ∀ q, q ∈ (a q).source,
      ∃ v : PD06.AbsoluteH (GC01.ActualAuxiliaryDouble x d n hn) 4,
        PD05.positiveReadback 4 (PD05.trueFourPointOrientation a ac)
          ((PD06.absoluteToUnivSupport (GC01.ActualAuxiliaryDouble x d n hn) 4).hom.hom v) ∧
        PD05.positiveReadback 4 (PD05.trueFourPointOrientation a ac)
          ((PD06.absoluteRestriction (GC01.ActualAuxiliaryDouble x d n hn) 4
            (range (GC01.inclusion (GC01.actualBoundary x d n hn) true))).hom v) ∧
        ∀ p : GC01.actualBoundary x d n hn,
          ∃ r : ℝ, 0 < r ∧
          ∃ f : C(PD04.V 3, GC01.actualBoundary x d n hn),
          ∃ G : C(PD04.V 4, SC01.Filled x d n),
            f 0 = p ∧
            (∀ y, chartAt PD06.Raw3 p (f y) = chartAt PD06.Raw3 p p + r • PD06.tanCube y) ∧
            (∀ y, y.ofLp 3 = -1 → G y = (f (PD06.tangentialProjection y)).val) ∧
            ∃ W : PD06.SignedCutWitness
              (range (GC01.inclusion (GC01.actualBoundary x d n hn) true))
              (PD06.capShellMaps (GC01.actualBoundary x d n hn) G),
              p.val ∈ interior (GC01.inclusion (GC01.actualBoundary x d n hn) true ⁻¹' W.T) ∧
              PD06.physicalBoundaryCubeRead x d n hn p f W.T
                (PD06.signInteger (SC09.outwardBoundarySign x d n hn p (chartAt PD06.Raw3 p p)))
                ((PD06.absoluteRestriction (GC01.ActualAuxiliaryDouble x d n hn) 4
                  (range (GC01.inclusion (GC01.actualBoundary x d n hn) true))).hom v) := by
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  let Gen := canonicalDoubleGenerators x d n hn
  let law := canonicalDoubleGenerators_laws x d n hn
  have allp := canonical_labelledInteriorUnit x d n hn
  obtain ⟨i₀,hi₀,ac₀,z₀,pos₀,stars⟩ :=
    GC02.actualCap_pinnedGlobalSupportAndStars x d n hn PUnit.unit.{1} Gen law
  obtain ⟨i,hi,ac,v,full,pos⟩ :=
    GC02.actualDouble_pinnedAbsoluteAndCap x d n hn PUnit.unit.{1} Gen law
  refine ⟨i,ac,v,full,pos,?_⟩

  let ε := canonicalCollarRadius x d n hn
  have he : 0 < ε := (canonicalCollarRadius_spec x d n hn).1
  let z := (absoluteRestriction (Y) 4 (F)).hom v
  intro p
  obtain ⟨r,hr,f,G,zero,coords,collar,bot,clock,unit⟩ := allp p
  refine ⟨r,hr,f,G,zero,coords,bot,?_⟩
  as_aux_lemma =>
    have fromWindows {β : ℤ} (H : ∃ W : SignedCutWitness (F) (capShellMaps (B) G),p.val ∈ interior ((inclusion (B) true) ⁻¹' W.T) ∧ supportRestriction 4 W.cf z = (integerToRationalRelativeH W.Tᶜ 4).hom (β • twoCopyCutClass (capShellMaps (B) G) W.glue W.T W.avoid)) :
        ∃ W : SignedCutWitness (F) (capShellMaps (B) G),p.val ∈ interior ((inclusion (B) true) ⁻¹' W.T) ∧ physicalBoundaryCubeRead x d n hn p f W.T β z := by
      obtain ⟨W,h,hw⟩ := H
      exact ⟨W,h,originalOutwardPointFromSameCut x d n hn G W.T W.cf β p f bot h W.glue W.avoid z hw⟩
    apply fromWindows
    as_aux_lemma =>
      apply normalizePhysicalCutFromClocks (B) p f zero G bot (Gen (.inr p)) _ ε r he hr collar clock
        _ ac z pos _ (fun q => convertChartModel tangentNormalSplit4.symm
          (signedNativePointChart (Gen (.inr p)) (actualDoubleGeneratorCalibration x d n hn (.inr p) (Gen (.inr p) q)) (law.2.1 _ _)))
      · intro q hj ep
        exact signedAtGenuineOverlap x d n hn Gen law (.inr p) (i q) q hj
          ((hi q).symm ▸ (actualGC01Data x d n hn).atlas.mem_chart_source q) ep (ac q)
      · exact stars (inclusion (B) true p.val) ⟨p.val,rfl⟩
      · exact unit

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
