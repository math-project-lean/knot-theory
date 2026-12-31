import Pro002Resume.OriginalEndSmoothMap
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open Pro002Resume.OriginalEndSmoothMap
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002Resume.OriginalEndMapDerivative

variable {K : Representative} {disk : ImmersedDisk K}

/-- The actual inherited boundary-complement inclusion has the numerical
identity derivative on the full space-time product. -/
theorem actual_boundary_cylinder_inclusion_derivative
    (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) :
    mfderiv Completion.ambientEndModel Completion.ambientEndModel
      (fun z : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime => (z.1.val,z.2)) p =
      ContinuousLinearMap.id ℝ (Model 3 × ℝ) := by
  let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
  have hSub : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : B → ImmersedCobordism.UnitS3) p.1 :=
    (contMDiff_subtype_val (I := 𝓡 3) (n := ∞)
      (U := KnotHolonomy.Family.KnotComplement.complementOpen
        (ASDGeometry.endKnot (K := K) side))).mdifferentiableAt (by simp)
  have hId : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (id : ↥Completion.PositiveTime → ↥Completion.PositiveTime) p.2 := mdifferentiableAt_id
  change mfderiv Completion.ambientEndModel Completion.ambientEndModel
    (Prod.map (Subtype.val : B → ImmersedCobordism.UnitS3)
      (id : ↥Completion.PositiveTime → ↥Completion.PositiveTime)) p = _
  rw [mfderiv_prodMap hSub hId]
  rw [actual_open_subtype_inclusion_derivative
    (KnotHolonomy.Family.KnotComplement.complementOpen (ASDGeometry.endKnot (K := K) side)) p.1,
    mfderiv_id]
  rfl

/-- The derivative of the literal smooth end map is exactly the original
endVector. The proof uses both actual inclusion derivatives, not a replacement
trivialization or an assumed native inverse. -/
theorem actualEndMap_derivative_is_original_endVector
    (G : Completion.Geometry disk) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (u : TangentSpace Completion.ambientEndModel p),
      mfderiv Completion.ambientEndModel (𝓡 4) (actualEndMap G side) p u =
        ASDGeometry.endVector G side (p.1.val,p.2)
          (actual_boundary_cylinder_is_off_surface G side p) u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro u
  let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
  let j := actualEndMap G side
  let c : B × ↥Completion.PositiveTime →
      ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime := fun z => (z.1.val,z.2)
  have hj : MDifferentiableAt Completion.ambientEndModel (𝓡 4) j p :=
    (actualEndMap_smooth G side).mdifferentiableAt (by simp)
  have hIncl : MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) (j p) :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞) (U := G.complementOpen)).mdifferentiableAt
      (by simp)
  have hLeft := mfderiv_comp p hIncl hj
  rw [original_complement_inclusion_derivative_is_identity G (j p)] at hLeft
  change mfderiv Completion.ambientEndModel (𝓡 4)
    ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ∘ j) p =
      mfderiv Completion.ambientEndModel (𝓡 4) j p at hLeft
  have hEnd : MDifferentiableAt Completion.ambientEndModel (𝓡 4)
      (ASDGeometry.openEndMap (K := K) (d := disk) side) (c p) := by
    cases side with
    | false => exact G.innerOpenEnd_immersion.contMDiff.mdifferentiableAt (by simp)
    | true => exact G.outerOpenEnd_immersion.contMDiff.mdifferentiableAt (by simp)
  have hcs : ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞ c :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
  have hc : MDifferentiableAt Completion.ambientEndModel Completion.ambientEndModel c p :=
    hcs.mdifferentiableAt (by simp)
  have hRight := mfderiv_comp p hEnd hc
  rw [actual_boundary_cylinder_inclusion_derivative side p] at hRight
  change mfderiv Completion.ambientEndModel (𝓡 4)
    (ASDGeometry.openEndMap (K := K) (d := disk) side ∘ c) p =
      mfderiv Completion.ambientEndModel (𝓡 4)
        (ASDGeometry.openEndMap (K := K) (d := disk) side) (c p) at hRight
  have hD : mfderiv Completion.ambientEndModel (𝓡 4) j p =
      mfderiv Completion.ambientEndModel (𝓡 4)
        (ASDGeometry.openEndMap (K := K) (d := disk) side) (c p) :=
    hLeft.symm.trans hRight
  dsimp only [ASDGeometry.endVector]
  rw [original_complement_inclusion_inverse_is_identity]
  exact congrArg (fun L : (Model 3 × ℝ) →L[ℝ] Model 4 => L u) hD

/-- The spatial slice derivative is the same original endVector evaluated
on the actual tangential product direction. -/
theorem actualEndSlice_derivative_is_original_endVector
    (G : Completion.Geometry disk) (side : Bool) (t : ↥Completion.PositiveTime)
    (b : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (v : TangentSpace (𝓡 3) b),
      mfderiv (𝓡 3) (𝓡 4) (actualEndSlice G side t) b v =
        ASDGeometry.endVector G side (b.val,t)
          (actual_boundary_cylinder_is_off_surface G side (b,t)) (v,0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
  have hEnd := (actualEndMap_smooth G side).mdifferentiableAt (x := (b,t)) (by simp)
  have hPair : MDifferentiableAt (𝓡 3) Completion.ambientEndModel
      (fun y : B => (y,t)) b :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  change mfderiv (𝓡 3) (𝓡 4) (actualEndMap G side ∘ fun y : B => (y,t)) b v = _
  rw [mfderiv_comp_apply b hEnd hPair, mfderiv_prod_left]
  exact actualEndMap_derivative_is_original_endVector G side (b,t) (v,0)

end Pro002Resume.OriginalEndMapDerivative
