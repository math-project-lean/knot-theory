import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveObstructionKernel
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMonodromy
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeComplementPoincare

/-!
# Native covariant closedness and the exact actual-complement H1 kernel

The closedness input is GaugeGeometry's actual native exterior derivative. The
coordinate symmetry is derived from that operation. The H1 obstruction vanishes
if and only if the genuine form has an actual globally smooth native primitive.
Linearity and descent to a quotient will be constructed separately.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)
local instance : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
  (complementAdjointBundleCore K b p ρ).Fiber x)
  (hB : ∀ i : Complement K, ContDiffOn ℝ ∞
    (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm) (complementFlatChart K i).target)
  (hclosed : ∀ (i : Complement K) q, q ∈ (complementFlatChart K i).target → ∀ u v,
    fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm) q u v =
    fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm) q v u)


/-- Exact kernel of the actual coordinate-Poincare obstruction. -/
theorem complementPrimitive_H1_zero_iff_exact :
    groupCohomology.H1π (adjointRep ρ)
      (complementPrimitiveCocycle K b p ρ B hB hclosed) = 0 ↔
    ∃ sectionField : (x : Complement K) → (complementAdjointBundleCore K b p ρ).Fiber x,
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, su2)) ∞
        (fun x => (⟨x, sectionField x⟩ : (complementAdjointBundleCore K b p ρ).TotalSpace)) ∧
      ∀ x, complementAdjointConnection K b p ρ sectionField x = B x := by
  apply primitiveMonodromy_H1_zero_iff_smoothPrimitive (complementSimplyConnectedOpenCover K) p ρ
    (fun i => complementPrimitiveFunction K b p ρ i B)
    (complementPrimitiveShift_locallyConstant K b p ρ B hB hclosed)
  · intro i x hx
    exact complementPrimitiveFunction_contMDiffAt K b p ρ i B (hB i) (hclosed i) hx
  · intro i x hx
    exact complementPrimitiveSection_covariantDerivative K b p ρ i B
      ((hB i).differentiableOn (by simp)) (hclosed i) hx

include hB in
/-- Actual native d-covariant closedness supplies all coordinate symmetry inputs. -/
theorem complementNativeClosed_coordinateSymmetry
    (hN : MDifferentiable (𝓡 3).tangent ((𝓡 3).prod 𝓘(ℝ, su2))
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        (⟨z.proj, B z.proj z.2⟩ : (complementAdjointBundleCore K b p ρ).TotalSpace)))
    (hclosedN : ∀ x, nativeCovariantExteriorDerivative (complementAdjointConnection K b p ρ) B hN x = 0) :
    ∀ (i : Complement K) x, x ∈ (complementFlatChart K i).target → ∀ u v,
      fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
        (complementFlatChart K i).symm) x u v =
      fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
        (complementFlatChart K i).symm) x v u := by
  intro i x hx u v
  exact complementCoordinateForm_symmetric_of_native_closed K b p ρ i B hN
    ((hB i).differentiableOn (by simp)) (fun y _ => hclosedN y) hx u v

/-- Native closed forms give native group cocycles through the actual primitive cover. -/
def complementNativePrimitiveCocycle
    (hN : MDifferentiable (𝓡 3).tangent ((𝓡 3).prod 𝓘(ℝ, su2))
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        (⟨z.proj, B z.proj z.2⟩ : (complementAdjointBundleCore K b p ρ).TotalSpace)))
    (hclosedN : ∀ x, nativeCovariantExteriorDerivative (complementAdjointConnection K b p ρ) B hN x = 0) :
    groupCohomology.cocycles₁ (adjointRep ρ) :=
  complementPrimitiveCocycle K b p ρ B hB
    (complementNativeClosed_coordinateSymmetry K b p ρ B hB hN hclosedN)

/-- The genuine native closed form has zero actual H1 obstruction exactly when
it is the native derivative of an actual globally smooth bundle section. -/
theorem complementNativePrimitive_H1_zero_iff_exact
    (hN : MDifferentiable (𝓡 3).tangent ((𝓡 3).prod 𝓘(ℝ, su2))
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        (⟨z.proj, B z.proj z.2⟩ : (complementAdjointBundleCore K b p ρ).TotalSpace)))
    (hclosedN : ∀ x, nativeCovariantExteriorDerivative (complementAdjointConnection K b p ρ) B hN x = 0) :
    groupCohomology.H1π (adjointRep ρ)
      (complementNativePrimitiveCocycle K b p ρ B hB hN hclosedN) = 0 ↔
    ∃ sectionField : (x : Complement K) → (complementAdjointBundleCore K b p ρ).Fiber x,
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, su2)) ∞
        (fun x => (⟨x, sectionField x⟩ : (complementAdjointBundleCore K b p ρ).TotalSpace)) ∧
      ∀ x, complementAdjointConnection K b p ρ sectionField x = B x :=
  complementPrimitive_H1_zero_iff_exact K b p ρ B hB
    (complementNativeClosed_coordinateSymmetry K b p ρ B hB hN hclosedN)

end KnotHolonomy.Dots.Development.FlatCorrespondence
