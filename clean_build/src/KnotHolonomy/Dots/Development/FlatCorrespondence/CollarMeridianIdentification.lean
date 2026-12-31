import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarAdditivePeriod
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridionalBoundary

/-! The new actual normal loop is the existing basedRadialMeridian at its
literal positive radius, with the endpoint casts and based whisker explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff
open Set Topology Filter Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Topology.CircleFundamentalGroup
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The literal inner radius of the chosen zero-coordinate normal circle. -/
def collarBaseRadius (K : Representative) : ℝ :=
  Real.exp (collarRadialCoordinate (innerRadius K) 0)

theorem collarBaseRadius_pos (K : Representative) : 0 < collarBaseRadius K := Real.exp_pos _

theorem collarBaseRadius_lt_inner (K : Representative) : collarBaseRadius K < innerRadius K := by
  calc
    collarBaseRadius K < Real.exp (Real.log (innerRadius K)) :=
      Real.exp_lt_exp.mpr (collarRadialCoordinate_lt _ _)
    _ = innerRadius K := Real.exp_log (innerRadius_pos K)

theorem collarBaseRadius_lt_tube (K : Representative) : collarBaseRadius K < tubeRadius K :=
  (collarBaseRadius_lt_inner K).trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))

/-- The two native basepoint expressions are literally the same tube point. -/
theorem collarRadialBase_eq (K : Representative) :
    radialMeridianCircleMap K (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 1 = collarComplementCover K 0 := by
  apply Subtype.ext
  rw [← (collarPositiveMeridian K).source, collarPositiveMeridian_actual]
  simp [radialMeridianCircleMap, radialTubePoint, radialSource, collarBaseRadius]

/-- The path equality includes the actual endpoint identification, not merely
an abstract equality of cyclic classes. -/
theorem collarPositiveMeridian_eq_radial (K : Representative) :
    collarPositiveMeridian K =
      (positiveLoop.map
        (radialMeridianCircleMap K (collarBaseRadius K) (collarBaseRadius_pos K)
          (collarBaseRadius_lt_tube K) 1).contMDiff.continuous).cast
        (collarRadialBase_eq K).symm (collarRadialBase_eq K).symm := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [collarPositiveMeridian_actual]
  exact (radialMeridianCircleMap_positiveLoop K (collarBaseRadius K)
    (collarBaseRadius_pos K) (collarBaseRadius_lt_tube K) 1 t).symm

/-- Endpoint casts are compatible with the actual based-whisker composition. -/
theorem basedWhisker_cast {X : Type*} [TopologicalSpace X] {b x y : X} (h : y = x)
    (η : Path.Homotopic.Quotient b x) (γ : Path.Homotopic.Quotient y y) :
    ((η.trans (γ.cast h.symm h.symm)).trans η.symm) =
      (((η.cast rfl h).trans γ).trans (η.cast rfl h).symm) := by
  cases h
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The exact actual reference whisker, with its proved endpoint cast. -/
def collarRadialWhisker (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x) :
    Path.Homotopic.Quotient b
      (radialMeridianCircleMap K (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) 1 1) :=
  (p (collarComplementCover K 0)).cast rfl (collarRadialBase_eq K)

/-- Literal equality with the previously fixed actual based normal-circle API.
It supplies no MAIN presentation or preferred-longitude identification. -/
theorem collarBasedPositiveMeridian_eq_basedRadialMeridian (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x) :
    collarBasedPositiveMeridian K b p =
      basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p) := by
  unfold collarBasedPositiveMeridian basedRadialMeridian collarRadialWhisker
  rw [collarPositiveMeridian_eq_radial, Path.Homotopic.Quotient.mk_cast]
  exact basedWhisker_cast (collarRadialBase_eq K) _ _

end KnotHolonomy.Dots.Development.FlatCorrespondence
