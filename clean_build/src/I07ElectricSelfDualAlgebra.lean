import I07OriginalLocalHodge

/-! Concrete electric coordinates on the original alternating two-form
carrier. The pointwise Hodge operator is unchanged. The only algebraic
input to the generic lemma is invertibility of its electric/magnetic block;
the original metric supplies this in the actual application. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ElectricSelfDualAlgebra
open I07OriginalFullCoverHodge

universe v
variable (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- Read the literal 01, 02, 03 coefficients, in the original pair order. -/
def electric : NativeAlternating 4 2 W →L[ℝ] (Fin 3 → W) :=
  ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj (Fin.castAdd 3 j)).comp (coefficients W)

/-- Read the literal 23, 31, 12 coefficients. -/
def magnetic : NativeAlternating 4 2 W →L[ℝ] (Fin 3 → W) :=
  ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj (Fin.natAdd 3 j)).comp (coefficients W)

def magneticCoefficients : (Fin 3 → W) →L[ℝ] (Fin 6 → W) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u k => Fin.addCases (m := 3) (n := 3) (fun _ => 0) u k
      map_add' := by
        intro u v
        funext k
        refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) k
        · simp only [Fin.addCases_left, Pi.add_apply, zero_add]
        · simp only [Fin.addCases_right, Pi.add_apply]
      map_smul' := by
        intro c u
        funext k
        refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) k
        · simp only [Fin.addCases_left, Pi.smul_apply, smul_zero]
        · simp only [Fin.addCases_right, Pi.smul_apply, RingHom.id_apply] }

def magneticLift : (Fin 3 → W) →L[ℝ] NativeAlternating 4 2 W :=
  (reconstruct W).comp (magneticCoefficients W)

theorem coefficients_magneticLift (u : Fin 3 → W) :
    coefficients W (magneticLift W u) =
      fun k => Fin.addCases (m := 3) (n := 3) (fun _ => 0) u k :=
  coefficients_reconstruct W _

@[simp] theorem electric_magneticLift (u : Fin 3 → W) :
    electric W (magneticLift W u) = 0 := by
  funext j
  change coefficients W (magneticLift W u) (Fin.castAdd 3 j) = 0
  rw [coefficients_magneticLift]
  exact Fin.addCases_left j

@[simp] theorem magnetic_magneticLift (u : Fin 3 → W) :
    magnetic W (magneticLift W u) = u := by
  funext j
  change coefficients W (magneticLift W u) (Fin.natAdd 3 j) = u j
  rw [coefficients_magneticLift]
  exact Fin.addCases_right j

theorem magneticLift_magnetic_of_electric_zero
    (T : NativeAlternating 4 2 W) (hT : electric W T = 0) :
    magneticLift W (magnetic W T) = T := by
  apply coefficients_injective W
  rw [coefficients_magneticLift]
  funext k
  refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.addCases_left]
    exact (congrFun hT j).symm
  · simp only [Fin.addCases_right]
    rfl

def electricMagneticBlock
    (H : NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W) :
    (Fin 3 → W) →L[ℝ] (Fin 3 → W) :=
  (electric W).comp (H.comp (magneticLift W))

theorem electric_zero_fixed_eq_zero
    (H : NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W)
    (hblock : Function.Injective (electricMagneticBlock W H))
    (T : NativeAlternating 4 2 W) (hfixed : H T = T)
    (hT : electric W T = 0) : T = 0 := by
  have hm : magnetic W T = 0 := by
    apply hblock
    change electric W (H (magneticLift W (magnetic W T))) =
      electricMagneticBlock W H 0
    rw [magneticLift_magnetic_of_electric_zero W T hT, hfixed, hT, map_zero]
  rw [← magneticLift_magnetic_of_electric_zero W T hT, hm, map_zero]

theorem electric_injective_on_fixed
    (H : NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W)
    (hblock : Function.Injective (electricMagneticBlock W H)) :
    Function.Injective (fun T : {T : NativeAlternating 4 2 W // H T = T} =>
      electric W T.val) := by
  intro T U he
  change electric W T.val = electric W U.val at he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply electric_zero_fixed_eq_zero W H hblock (T.val - U.val)
  · rw [map_sub, T.property, U.property]
  · rw [map_sub, he, sub_self]

theorem electric_surjective_on_fixed
    (H : NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W)
    (hH : ∀ T, H (H T) = T)
    (hblock : Function.Surjective (electricMagneticBlock W H)) :
    Function.Surjective (fun T : {T : NativeAlternating 4 2 W // H T = T} =>
      electric W T.val) := by
  intro u
  obtain ⟨v, hv⟩ := hblock ((2 : ℝ) • u)
  let T := (1 / 2 : ℝ) • (magneticLift W v + H (magneticLift W v))
  have hfixed : H T = T := by
    dsimp only [T]
    rw [map_smul, map_add, hH, add_comm]
  refine ⟨⟨T, hfixed⟩, ?_⟩
  change electric W ((1 / 2 : ℝ) •
    (magneticLift W v + H (magneticLift W v))) = u
  rw [map_smul, map_add, electric_magneticLift, zero_add]
  change (1 / 2 : ℝ) • electricMagneticBlock W H v = u
  rw [hv, smul_smul]
  norm_num

theorem electric_bijective_on_fixed
    (H : NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W)
    (hH : ∀ T, H (H T) = T)
    (hblock : Function.Bijective (electricMagneticBlock W H)) :
    Function.Bijective (fun T : {T : NativeAlternating 4 2 W // H T = T} =>
      electric W T.val) :=
  ⟨electric_injective_on_fixed W H hblock.1,
    electric_surjective_on_fixed W H hH hblock.2⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ElectricSelfDualAlgebra
