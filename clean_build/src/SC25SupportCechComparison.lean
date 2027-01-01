import SC25SupportAffineClosure

/-! Finite local support comparison on the original pulled-back smooth
species.  Each cell hypothesis is discharged by the explicit chart
contractions in the geometric specialization. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P013Actual P009Applications P009Relative P022SelectedSupport

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def localRestriction {X : Type} [TopologicalSpace X]
    (ι : C(X,SC01.Filled x d n)) (O : Set X) : C(O,SC01.Filled x d n) :=
  ι.comp ⟨Subtype.val,continuous_subtype_val⟩

theorem localSmooth_restriction {X : Type} [TopologicalSpace X]
    (ι : C(X,SC01.Filled x d n)) (O : Set X) :
    (localSmooth x d n hn ι).preimage (subsetSingularInclusion O) =
      localSmooth x d n hn (localRestriction x d n ι O) := by
  ext q s
  rfl

theorem local_supported_quasiIso {X : Type} [TopologicalSpace X]
    (ι : C(X,SC01.Filled x d n)) (O : Set X)
    (h : QuasiIso (P013Local.absoluteInclusion x d n hn
      (localRestriction x d n ι O))) :
    QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE
      (supportLE (K:=localSmooth x d n hn ι) le_top O)) rationalCoeff) := by
  apply supported_quasiIso
  rw [localSmooth_restriction]
  exact h

theorem localSmooth_comparison_of_cover {X : Type} [TopologicalSpace X]
    (ι : C(X,SC01.Filled x d n)) {m : ℕ} (U : Fin m → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (cells : ∀ (p : ℕ) (l : actualOrderedLabels (ι:=Fin m) (p+1)),
      QuasiIso (P013Local.absoluteInclusion x d n hn
        (localRestriction x d n ι (actualLabelIntersection U l)))) :
    QuasiIso (P013Local.absoluteInclusion x d n hn ι) := by
  let K := localSmooth x d n hn ι
  letI := localSmooth_full_quasiIso x d n hn ι U hU hcov
  letI := species_full_quasiIso (⊤ : (Singular (Y:=X)).Subcomplex) ordinary_affine_closed
    (subdivisionPacket ⊤ ordinary_affine_closed) ordinarySmallPacket U hU hcov
  have hcells : ∀ (p : ℕ) (l : actualOrderedLabels (ι:=Fin m) (p+1)),
      QuasiIso (P022Rows.cellInclusion U (show K ≤ ⊤ from le_top) l) := by
    intro p l
    have H := local_supported_quasiIso x d n hn ι (actualLabelIntersection U l) (cells p l)
    apply P022SelectedOrdered.quasiIso_homOfLE_congr _
      (supportLE (K:=K) le_top (actualLabelIntersection U l))
    · exact actual_intersection_positive K U l
    · exact actual_intersection_positive ⊤ U l
    · exact H
  letI := P022Global.fullComparison_of_cells U (show K ≤ ⊤ from le_top) hcells
  have hread : fullInclusion (show K ≤ ⊤ from le_top) ≫
      (ordinaryTopChainIso (Y:=X)).hom = P013Local.absoluteInclusion x d n hn ι := by
    let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
    change F.map (SSet.Subcomplex.homOfLE (show K ≤ ⊤ from le_top)) ≫
      F.map (SSet.Subcomplex.topIso (Singular (Y:=X))).hom = F.map K.ι
    rw [← F.map_comp]
    rfl
  rw [← hread]
  infer_instance

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
