import CT02OriginalMeridianExact

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT02Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

variable {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : ImmersedDisk K)

/-- A lift of the surviving original shell generator, obtained from the
proved surjectivity. Only this splitting is chosen; the coordinate-ball
boundary meridians and their maps remain the physical original ones. -/
def shellGeneratorLift : integralSingularHomology 3 (exterior d) :=
  Classical.choose (exteriorToShell_surjective d 1)

theorem shellGeneratorLift_coordinate :
    exteriorToShell d (shellGeneratorLift d) = 1 :=
  Classical.choose_spec (exteriorToShell_surjective d 1)

theorem meridianCombination_shell_zero (a : ActualDoublePoint d → ℤ) :
    exteriorToShell d (meridianCombination d a) = 0 :=
  (exteriorH3_exact d _).mpr ⟨a, rfl⟩

/-- The direct sum of the actual finite boundary meridians and the surviving
shell generator. This construction proves, rather than assumes, the
complete integral degree-three size of the original complement. -/
def exteriorAssembly : ((ActualDoublePoint d → ℤ) × ℤ) →ₗ[ℤ]
    integralSingularHomology 3 (exterior d) :=
  (meridianCombination d).coprod
    (LinearMap.toSpanSingleton ℤ _ (shellGeneratorLift d))

theorem exteriorAssembly_apply (a : (ActualDoublePoint d → ℤ) × ℤ) :
    exteriorAssembly d a = meridianCombination d a.1 + a.2 • shellGeneratorLift d := by
  simp only [exteriorAssembly, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]
  exact congrArg (fun v => meridianCombination d a.1 + v)
    (int_smul_eq_zsmul (inferInstance : Module ℤ
      (integralSingularHomology 3 (exterior d))) a.2 (shellGeneratorLift d))

theorem exteriorAssembly_shell (a : (ActualDoublePoint d → ℤ) × ℤ) :
    exteriorToShell d (exteriorAssembly d a) = a.2 := by
  rw [exteriorAssembly_apply, map_add, map_zsmul,
    meridianCombination_shell_zero, shellGeneratorLift_coordinate]
  simp

theorem exteriorAssembly_bijective : Function.Bijective (exteriorAssembly d) := by
  constructor
  · intro p q h
    have hk : p.2 = q.2 := by
      have h' := congrArg (exteriorToShell d) h
      simpa only [exteriorAssembly_shell] using h'
    apply Prod.ext
    · apply meridianCombination_injective d
      rw [exteriorAssembly_apply, exteriorAssembly_apply, hk] at h
      exact add_right_cancel h
    · exact hk
  · intro z
    let k := exteriorToShell d z
    have hz : exteriorToShell d (z - k • shellGeneratorLift d) = 0 := by
      rw [map_sub, map_zsmul, shellGeneratorLift_coordinate]
      simp [k]
    obtain ⟨a, ha⟩ := (exteriorH3_exact d _).mp hz
    refine ⟨(a, k), ?_⟩
    rw [exteriorAssembly_apply]
    change meridianCombination d a + k • shellGeneratorLift d = z
    rw [ha, sub_add_cancel]

def exteriorAssemblyEquiv : ((ActualDoublePoint d → ℤ) × ℤ) ≃ₗ[ℤ]
    integralSingularHomology 3 (exterior d) :=
  LinearEquiv.ofBijective (exteriorAssembly d) (exteriorAssembly_bijective d)

def exteriorH3Coordinates : integralSingularHomology 3 (exterior d) ≃ₗ[ℤ]
    ((ActualDoublePoint d → ℤ) × ℤ) :=
  (exteriorAssemblyEquiv d).symm

theorem exteriorH3Coordinates_meridian (y : ActualDoublePoint d) :
    exteriorH3Coordinates d (boundaryMeridian d y) = (Pi.single y 1, 0) := by
  apply (exteriorAssemblyEquiv d).injective
  change exteriorAssemblyEquiv d ((exteriorAssemblyEquiv d).symm (boundaryMeridian d y)) = _
  rw [LinearEquiv.apply_symm_apply]
  change boundaryMeridian d y = exteriorAssembly d (Pi.single y 1, 0)
  rw [exteriorAssembly_apply]
  simp only [boundaryMeridian, zero_zsmul, add_zero]

theorem exteriorH3Coordinates_shell (z : integralSingularHomology 3 (exterior d)) :
    (exteriorH3Coordinates d z).2 = exteriorToShell d z := by
  have h := exteriorAssembly_shell d (exteriorH3Coordinates d z)
  change exteriorToShell d
    (exteriorAssemblyEquiv d ((exteriorAssemblyEquiv d).symm z)) = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Complete actual degree-three complement output: the exact native
boundary inclusion, its injective integral meridians, the exact shell
quotient, and the full integral coordinates. -/
structure ComplementH3Data where
  boundaryCoordinates : integralSingularHomology 3
    (KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupOverlap d) ≃ₗ[ℤ]
      (ActualDoublePoint d → ℤ)
  boundaryCoordinates_exact : boundaryCoordinates = CT02Original.boundaryCoordinates d
  meridians : (ActualDoublePoint d → ℤ) →ₗ[ℤ] integralSingularHomology 3 (exterior d)
  meridians_exact : meridians = meridianCombination d
  meridians_physical : meridians =
    (integralSingularHomologyMap 3 (boundaryInclusion d)).comp boundaryCoordinates.symm.toLinearMap
  meridians_injective : Function.Injective meridians
  shellQuotient : integralSingularHomology 3 (exterior d) →ₗ[ℤ] ℤ
  shellQuotient_exact : shellQuotient = exteriorToShell d
  sequence_exact : Function.Exact meridians shellQuotient
  shellQuotient_surjective : Function.Surjective shellQuotient
  coordinates : integralSingularHomology 3 (exterior d) ≃ₗ[ℤ]
    ((ActualDoublePoint d → ℤ) × ℤ)
  coordinates_meridian : ∀ y,
    coordinates (meridians (Pi.single y 1)) = (Pi.single y 1, 0)
  coordinates_shell : ∀ z, (coordinates z).2 = shellQuotient z

/-- Every field comes from the actual finite coordinate-ball cover and its
literal integral homology sequence. No homology value is added as a premise. -/
def actualComplementH3Data : ComplementH3Data d where
  boundaryCoordinates := CT02Original.boundaryCoordinates d
  boundaryCoordinates_exact := rfl
  meridians := meridianCombination d
  meridians_exact := rfl
  meridians_physical := meridianCombination_is_boundary_inclusion d
  meridians_injective := meridianCombination_injective d
  shellQuotient := exteriorToShell d
  shellQuotient_exact := rfl
  sequence_exact := exteriorH3_exact d
  shellQuotient_surjective := exteriorToShell_surjective d
  coordinates := exteriorH3Coordinates d
  coordinates_meridian := exteriorH3Coordinates_meridian d
  coordinates_shell := exteriorH3Coordinates_shell d

#print axioms actualComplementH3Data

#print axioms exteriorAssembly_bijective
#print axioms exteriorH3Coordinates
#print axioms exteriorH3Coordinates_meridian

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT02Original
