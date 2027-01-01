import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentComplexPureTensor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08OrderedSmoothPoleConsumer

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set AlgebraicTopology
open scoped TensorProduct Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace
open CurrentSphereGeometry

/-- Literal scalar extension of the checked positive rational geometric
sphere class. Its sign is carried by the retained equator orientation,
not assigned from a chosen complex basis. -/
def currentComplexSpherePositive : currentH2CObject Sphere2 :=
  (tensorSingularHomologyIso (TopCat.of Sphere2) 2).hom
    ((1 : ℂ) ⊗ₜ[ℚ] currentPositiveSphereGenerator)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (j : Fin n) (i : Fin 2)

def currentFilledRationalMembrane :
    (rationalH 2).obj (TopCat.of (CapFilledCarrier x d n)) :=
  (rationalH 2).map (TopCat.ofHom (forgetActualInterior x d n hn))
    ((currentInteriorAdjacentClass x d n hn
      (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
      (currentNumberedRadialSheet x d n hn j) (originalInteriorCircle x d i)).hom (ULift.up (1:ℚ)))

def currentFilledComplexMembrane : currentH2CObject (CapFilledCarrier x d n) :=
  (tensorSingularHomologyIso (TopCat.of (CapFilledCarrier x d n)) 2).hom
    ((1 : ℂ) ⊗ₜ[ℚ] currentFilledRationalMembrane x d n hn j i)

/-- True complex singular H₂ of the actual filled cap receives the
actual smooth sphere, with the exact corresponding signed membrane.
No unrelated complex-linear vector space is substituted. -/
theorem currentSmoothSphere_push_actualComplexMembrane :
    letI := capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    let f := currentOrderedInteriorSphere x d n hn j i
    ∃ (k : C(Sphere2,ActualCapInterior x d n hn)) (P : f.Homotopy k),
      ContMDiff (𝓡 2) IC ∞ (fun a => (k a).val) ∧ IsCompact (range P) ∧
      (∀ t : I, P (t,Sphere2.north)=f Sphere2.north ∧ P (t,Sphere2.south)=f Sphere2.south) ∧
      ((complexH 2).map (TopCat.ofHom ((forgetActualInterior x d n hn).comp k)))
        currentComplexSpherePositive = currentFilledComplexMembrane x d n hn j i := by
  letI := capFilledChartedSpace x d n hn
  dsimp only
  obtain ⟨k,Q,hk,hQ,hp,_,hclass,_⟩ := currentOrdered_smooth_relative_poles x d n hn j i
  refine ⟨k,Q,hk,hQ,hp,?_⟩
  unfold currentComplexSpherePositive currentFilledComplexMembrane
  rw [tensorSingular_naturality_on_classes]
  congr 1
  unfold currentFilledRationalMembrane
  have hh : TopCat.ofHom ((forgetActualInterior x d n hn).comp k) =
      TopCat.ofHom k ≫ TopCat.ofHom (forgetActualInterior x d n hn) := rfl
  rw [hh,Functor.map_comp]
  exact congrArg (fun v => (1 : ℂ) ⊗ₜ[ℚ]
    (rationalH 2).map (TopCat.ofHom (forgetActualInterior x d n hn)) v) hclass

theorem currentFilledComplexMembrane_zero :
    currentFilledComplexMembrane x d n hn ⟨0,hn⟩ i = 0 := by
  unfold currentFilledComplexMembrane currentFilledRationalMembrane
  have hprev : currentPreviousSheet n (⟨0,hn⟩ : Fin n) = ⟨0,hn⟩ := Fin.ext rfl
  rw [hprev, currentInteriorAdjacentClass_diagonal]
  simp

#print axioms currentSmoothSphere_push_actualComplexMembrane
#print axioms currentFilledComplexMembrane_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
