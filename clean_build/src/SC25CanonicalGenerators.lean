import SC25Fundamental

/-! The actual GC01 certificate retains its literal generator family.
This lemma exposes that existing family and its true-copy chart identity;
it makes no assertion that the separately chosen PD11 generators equal it. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem exists_canonicalPhysicalGenerators :
    ∃ G : GC01.ActualDoubleGenerator x d n hn →
      OpenPartialHomeomorph (GC01.ActualAuxiliaryDouble x d n hn) GC02.DoubleCoordinates,
      GC01.ProducedGeneratorOrientationLaws x d n hn G (GC01.actualGC01Data x d n hn).atlas ∧
      ∀ (side : Bool) (p : SC01.Filled x d n),
        G (Sum.inl (side,p)) = GC01.actualDoubleInteriorChart x d n hn side p := by
  rcases (GC01.actualGC01Data x d n hn).certificate with
    ⟨ε, hε, γ, H, hH, hγ, hI, hU, he, hM, hA, hC, hT, hL, hrest⟩
  exact ⟨_, hL, fun side p => rfl⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
