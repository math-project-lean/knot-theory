import KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm

/-! The actual product end and its actual inverse on the original physical
end. These identities supply genuine inverse derivatives for transporting
the original Cartan formulas and vector fields; no coordinate isomorphism
or tangent realization is introduced as an extra hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndInverse
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeProductEndSmoothOneForm NativeProductEndVectorEquiv NativeEndTranslation
open NativeEndParameterGeometry PositiveWeightSupply

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem nativeProductEndPoint_injective (side : Bool) :
    Injective (nativeProductEndPoint G side) := by
  intro p p' h
  have hval : ASDGeometry.openEndMap (d := d) side (p.1.val,p.2) =
      ASDGeometry.openEndMap (d := d) side (p'.1.val,p'.2) := congrArg Subtype.val h
  have hp := (actualOpenEnd_isOpenEmbedding G side).injective hval
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst hp)
  · exact congrArg (fun z : UnitS3 × Completion.PositiveTime => z.2) hp

/-- The exact endVector is composed with the actual boundary inclusion.
Both factors have already proved continuous-linear inverses. -/
theorem nativeProductEndPoint_mfderiv_isInvertible (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p).IsInvertible := by
  letI := G.ambientCharts; letI := G.ambientManifold
  obtain ⟨L,hL⟩ := boundaryInclusion_isInvertible (ASDGeometry.endKnot (K := K) side) p.1
  let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
  refine ⟨(L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (nativeProductEndVectorEquiv G side (p.1.val,p.2) hp),?_⟩
  ext X
  change nativeProductEndVectorEquiv G side (p.1.val,p.2) hp (L X.1,X.2) = _
  rw [nativeProductEndVectorEquiv_apply,nativeProductEndPoint_mfderiv]
  congr 1
  exact Prod.ext (congrArg (fun A => A X.1) hL) rfl

/-- The physical inverse uses the retained original boundary projection
and positive-time parameter. Its totalization only supplies a value away
from this original open end. -/
def nativeProductEndParameter (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) :
    KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime :=
  (endBoundary G side anchor q,(endParameter G side anchor q).2)

theorem nativeProductEndParameter_contMDiffAt (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ (nativeProductEndParameter G side anchor) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (endBoundary_contMDiffAt G side anchor q hq).prodMk
    (contMDiffAt_snd.comp q (endParameter_contMDiffAt G side anchor q hq))

theorem nativeProductEndPoint_parameter (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    nativeProductEndPoint G side (nativeProductEndParameter G side anchor q) = q := by
  change ASDGeometry.endPoint G side (endParameter G side anchor q) _ = q
  exact endPoint_endParameter G side anchor q hq

theorem nativeProductEndParameter_point (side : Bool) (anchor : physicalEndOpen G side)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) :
    nativeProductEndParameter G side anchor (nativeProductEndPoint G side p) = p := by
  apply nativeProductEndPoint_injective G side
  exact nativeProductEndPoint_parameter G side anchor (nativeProductEndPoint G side p)
    ⟨(p.1.val,p.2),rfl⟩

/-- Differentiating the actual inverse on its actual open domain gives
the identity on every original physical tangent vector. -/
theorem nativeProductEndPoint_parameter_mfderiv (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (X : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side)
        (nativeProductEndParameter G side anchor q)
      (mfderiv (𝓡 4) Completion.ambientEndModel (nativeProductEndParameter G side anchor) q X) = X := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have he : nativeProductEndPoint G side ∘ nativeProductEndParameter G side anchor =ᶠ[𝓝 q]
      (id : ASDGeometry.Complement G → ASDGeometry.Complement G) := by
    filter_upwards [(physicalEndOpen G side).isOpen.mem_nhds hq] with y hy
    exact nativeProductEndPoint_parameter G side anchor y hy
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [mfderiv_comp q
      ((nativeProductEndPoint_contMDiff G side _).mdifferentiableAt (by simp))
      ((nativeProductEndParameter_contMDiffAt G side anchor q hq).mdifferentiableAt (by simp)),
    mfderiv_id] at hd
  exact congrArg (fun L => L X) hd

theorem nativeProductEndParameter_mfderiv_isInvertible (side : Bool)
    (anchor : physicalEndOpen G side) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (mfderiv (𝓡 4) Completion.ambientEndModel (nativeProductEndParameter G side anchor) q).IsInvertible := by
  letI := G.ambientCharts; letI := G.ambientManifold
  obtain ⟨L,hL⟩ := nativeProductEndPoint_mfderiv_isInvertible G side
    (nativeProductEndParameter G side anchor q)
  refine ⟨L.symm,?_⟩
  ext X
  apply L.injective
  change L (L.symm X) = L
    (mfderiv (𝓡 4) Completion.ambientEndModel (nativeProductEndParameter G side anchor) q X)
  rw [L.apply_symm_apply]
  symm
  have h := nativeProductEndPoint_parameter_mfderiv G side anchor q hq X
  rw [← hL] at h
  exact h

#print axioms nativeProductEndPoint_mfderiv_isInvertible
#print axioms nativeProductEndParameter_mfderiv_isInvertible

end KnotHolonomy.ContractRevision20261020.NativeProductEndInverse
