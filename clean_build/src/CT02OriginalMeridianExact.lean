import CT02OriginalComplement

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT02Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261027
open NativeActualExteriorBallCover NativeActualExteriorLowHomology
open NativeActualBlowdownRelativeH4 NativeActualAmbientHigherHomology
open NativeActualPunctureChartPush

variable {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : ImmersedDisk K)

/-- The actual continuous inclusion of the finite family of physical
coordinate-ball boundary annuli into the original complement. -/
def boundaryInclusion : C(↥(actualPreBlowupOverlap d), exterior d) :=
  singularPairRestriction (actualPreBlowupBallsMap d) (fun _ h => h)

/-- The meridian map is literally the homology map of the physical boundary
inclusion. This is the actual naturality square for the same open excision,
with the same integral connecting homomorphism. -/
theorem meridianCombination_is_boundary_inclusion :
    meridianCombination d =
      (integralSingularHomologyMap 3 (boundaryInclusion d)).comp
        (boundaryCoordinates d).symm.toLinearMap := by
  apply LinearMap.ext
  intro a
  let c := (actualPreBlowupConnectingH4Equiv d).symm ((boundaryCoordinates d).symm a)
  have h := LinearMap.congr_fun
    (integralRelativeConnecting_natural 3 (actualPreBlowupBallsMap d)
      (fun _ h => h)) c
  rw [← actualExteriorRelativeExcisionEquiv_toLinearMap] at h
  change integralSingularHomologyMap 3 (boundaryInclusion d)
      ((actualPreBlowupConnectingH4Equiv d) c) =
    integralRelativeConnecting 3 (globalExteriorOpen d : Set (PuncturedSpace d))
      ((actualExteriorRelativeExcisionEquiv 4 d) c) at h
  dsimp only [c] at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- No relation is lost among these genuine boundary meridians: the
previous shell H4 vanishes, so exactness makes the connecting map injective. -/
theorem meridianCombination_injective : Function.Injective (meridianCombination d) := by
  have h4 : Subsingleton (integralSingularHomology 4 (PuncturedSpace d)) :=
    actualPuncturedSpaceHomology_subsingleton 4 (by decide) (by decide) d
  letI := h4
  have hc : Function.Injective
      (integralRelativeConnecting 3 (globalExteriorOpen d : Set (PuncturedSpace d))) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    change integralRelativeConnecting 3 (globalExteriorOpen d : Set (PuncturedSpace d)) z = 0 at hz
    obtain ⟨w, hw⟩ :=
      (integralRelative_exact_relative 3 (globalExteriorOpen d : Set (PuncturedSpace d)) z).mp hz
    have hw0 : w = 0 := Subsingleton.elim _ _
    simpa only [hw0, map_zero] using hw.symm
  exact hc.comp (relativeMeridianCoordinates d).symm.injective

/-- The boundary meridians are exactly the kernel of the actual map to
the surviving shell H3. This is the finite original complement MV sequence. -/
theorem exteriorH3_exact : Function.Exact (meridianCombination d) (exteriorToShell d) := by
  intro z
  constructor
  · intro hz
    have hi : integralSingularHomologyMap 3
        (singularSubspaceInclusion (globalExteriorOpen d : Set (PuncturedSpace d))) z = 0 := by
      exact (shellH3Coordinates d).map_eq_zero_iff.mp hz
    obtain ⟨c, hc⟩ :=
      (integralRelative_exact_subspace 3 (globalExteriorOpen d : Set (PuncturedSpace d)) z).mp hi
    exact ⟨relativeMeridianCoordinates d c, by simpa [meridianCombination] using hc⟩
  · rintro ⟨a, rfl⟩
    have hi :=
      (integralRelative_exact_subspace 3 (globalExteriorOpen d : Set (PuncturedSpace d))
        (meridianCombination d a)).mpr ⟨(relativeMeridianCoordinates d).symm a, rfl⟩
    change shellH3Coordinates d
      (integralSingularHomologyMap 3
        (singularSubspaceInclusion (globalExteriorOpen d : Set (PuncturedSpace d)))
        (meridianCombination d a)) = 0
    rw [hi, map_zero]

/-- The surviving shell coordinate is onto, with the finite ball meridians
accounted for by the preceding exact kernel equality. -/
theorem exteriorToShell_surjective : Function.Surjective (exteriorToShell d) :=
  (shellH3Coordinates d).surjective.comp (actualShellExteriorH3Inclusion_surjective d)

theorem boundaryMeridian_is_physical (y : ActualDoublePoint d) :
    boundaryMeridian d y = integralSingularHomologyMap 3 (boundaryInclusion d)
      ((boundaryCoordinates d).symm (Pi.single y 1)) := by
  unfold boundaryMeridian
  rw [meridianCombination_is_boundary_inclusion]
  rfl

#print axioms meridianCombination_is_boundary_inclusion
#print axioms meridianCombination_injective
#print axioms exteriorH3_exact
#print axioms exteriorToShell_surjective

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT02Original
