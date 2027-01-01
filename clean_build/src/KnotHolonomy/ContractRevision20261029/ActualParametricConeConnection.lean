import KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests

/-! Joint smoothness for the ORIGINAL boundary connection acting on an
actual time-dependent test. The auxiliary product form is the literal
pullback of the same A by the first projection; its smoothness and exact
slice derivative are proved, not assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualParametricConeConnection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests

variable (K : Representative)

/-- Literal first-projection pullback of the original connection form. -/
def actualConeProductConnectionForm
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) :
    TangentMatrixForm ((𝓡 3).prod 𝓘(ℝ,ℝ)) (M := Complement K × ℝ) :=
  fun p => (A p.1).comp (ContinuousLinearMap.fst ℝ _ _)

theorem actualConeProductConnectionForm_su2
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x v, A x v ∈ su2) (p : Complement K × ℝ)
    (v : TangentSpace ((𝓡 3).prod 𝓘(ℝ,ℝ)) p) :
    actualConeProductConnectionForm K A p v ∈ su2 := hA p.1 v.1

theorem actualConeProductConnectionForm_contMDiff
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle ((𝓡 3).prod 𝓘(ℝ,ℝ)) (Complement K × ℝ) =>
        actualConeProductConnectionForm K A z.proj z.2) := by
  have hfst : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 3) ∞
      (Prod.fst : Complement K × ℝ → Complement K) := contMDiff_fst
  have h := hreg.comp (hfst.contMDiff_tangentMap (m := ∞) (by simp))
  apply h.congr
  intro z
  change A z.proj.1 z.2.1 = A z.proj.1
    (mfderiv ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 3) Prod.fst z.proj z.2)
  rw [mfderiv_fst]
  rfl

/-- Actual time-parametric spatial fields are smooth in the same product. -/
theorem actualConeSpatialProductField_contMDiff
    (X : (x : Complement K) → TangentSpace (𝓡 3) x)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 3) (Complement K)))) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) ((𝓡 3).prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun p : Complement K × ℝ =>
        (⟨p,(X p.1,0)⟩ : TangentBundle ((𝓡 3).prod 𝓘(ℝ,ℝ)) (Complement K × ℝ))) := by
  have h0 : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent ∞
      (fun t : ℝ => (⟨t,(0 : ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ,ℝ))
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ))).comp
    ((hX.comp contMDiff_fst).prodMk (h0.comp contMDiff_snd))

/-- The derivative of the SAME literal spatial slice is its actual
product derivative on (X,0), with no derivative of the parameter. -/
theorem actualConeParametric_mvfderiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Complement K × ℝ → V)
    (hf : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ f)
    (p : Complement K × ℝ) (v : TangentSpace (𝓡 3) p.1) :
    mvfderiv (𝓡 3) (fun x => f (x,p.2)) p.1 v =
      mvfderiv ((𝓡 3).prod 𝓘(ℝ,ℝ)) f p (v,0) := by
  have h := mvfderiv_comp_apply (I := (𝓡 3).prod 𝓘(ℝ,ℝ)) (I' := 𝓡 3)
    (g := f) (f := fun x : Complement K => (x,p.2)) p.1
    ((hf p).mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
  rw [mfderiv_prod_left] at h
  exact h

/-- The exact original connection derivative along every actual smooth
spatial field is jointly smooth for the SAME smooth test family. -/
theorem actualConeParametric_covariant_contMDiff
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x v, A x v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K × ℝ → HilbertSU2)
    (hf : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,HilbertSU2) ∞ f)
    (X : (x : Complement K) → TangentSpace (𝓡 3) x)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 3) (Complement K)))) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,HilbertSU2) ∞
      (fun p : Complement K × ℝ =>
        hilbertNativeAdjointConnection (𝓡 3) A hA (fun x => f (x,p.2)) p.1 (X p.1)) := by
  have h := (hilbertNativeAdjointConnection_evaluation_contMDiff
    ((𝓡 3).prod 𝓘(ℝ,ℝ)) (actualConeProductConnectionForm K A)
    (actualConeProductConnectionForm_su2 K A hA)
    (actualConeProductConnectionForm_contMDiff K A hreg) f hf).comp
    (actualConeSpatialProductField_contMDiff K X hX)
  apply h.congr
  intro p
  change hilbertNativeAdjointConnection (𝓡 3) A hA (fun x => f (x,p.2)) p.1 (X p.1) =
    hilbertNativeAdjointConnection ((𝓡 3).prod 𝓘(ℝ,ℝ))
      (actualConeProductConnectionForm K A) (actualConeProductConnectionForm_su2 K A hA)
      f p (X p.1,0)
  rw [hilbertNativeAdjointConnection_apply,hilbertNativeAdjointConnection_apply,
    actualConeParametric_mvfderiv K f hf p (X p.1)]
  rfl

/-- Reconstruction uses the original patched coframe. Its joint evaluation
on any original smooth spatial field is smooth. -/
theorem actualConeParametric_reconstruct_contMDiff {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
    (X : (x : Complement K) → TangentSpace (𝓡 3) x)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 3) (Complement K)))) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,HilbertSU2) ∞
      (fun p : Complement K × ℝ => (fiberReconstruct K nu z₀ p.1 (g p)).2 (X p.1)) := by
  simp only [fiberReconstruct,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
  apply contMDiff_finsetSum
  intro i _
  have hcoef := ((patchedConeCoframe_contMDiff K hnu z₀ i).comp hX).comp
    (contMDiff_fst (I := 𝓡 3) (J := 𝓘(ℝ,ℝ)) (M := Complement K) (N := ℝ))
  have hcomp := (PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) i.succ :
    RealForm →L[ℝ] HilbertSU2).contMDiff.comp hg
  exact hcoef.smul hcomp

#print axioms actualConeProductConnectionForm_contMDiff
#print axioms actualConeParametric_mvfderiv
#print axioms actualConeParametric_covariant_contMDiff
#print axioms actualConeParametric_reconstruct_contMDiff
end KnotHolonomy.ContractRevision20261029.ActualParametricConeConnection
end
