import SC24LowerPrismIntegral
import SC28ComplexPairingCupBoundary

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
open Set CategoryTheory Manifold
open scoped Simplicial BigOperators Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open Universal SC20Actual SC22 SC22R1
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem lowerCellEvaluation_diagonal (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋l.degree⦌) :
    lowerCellEvaluation x d n hn l.degree l a b s (diagonal l.degree) =
      simplexIntegral x d n hn l.degree s.val s.property (filledLowerWedge x d n hn l a b) := by
  let c : Universal.Cell := (List.range (l.degree+1)).map (fun j => (j,j))
  have hc : Valid l.degree l.degree c := by cases l <;> decide
  have hm (right : Bool) : cellMap l.degree l.degree c hc right = 𝟙 ⦋l.degree⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    cases l <;> fin_cases i <;> cases right <;> rfl
  change lowerCellEvaluation x d n hn l.degree l a b s (simplex c) = _
  rw [lowerCellEvaluation_valid x d n hn l.degree l a b s c hc]
  unfold realizeCell
  rw [hm false,hm true]
  simp only [op_id]
  erw [(actualSmoothSingular x d n hn).map_id]
  exact lowerPairIntegral_diagonal x d n hn l a b s

/-- The explicit cochain is integration over the same fixed universal
four-prism, on the original admissible degree-three chain object. -/
def lowerPrismCochain (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right) : Cochain (actualSmoothSingular x d n hn) l.pred :=
  cochainOfValues (actualSmoothSingular x d n hn) l.pred (lowerPrismValue x d n hn l a b)

def lowerShuffleCochain (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right) : Cochain (actualSmoothSingular x d n hn) l.degree :=
  cochainOfValues (actualSmoothSingular x d n hn) l.degree
    (fun s => lowerCellEvaluation x d n hn l.degree l a b s (alexanderWhitneyDiagonal l.degree))

/-- The actual source wedge and the actual integral AW-shuffle chain
already differ by this explicit coboundary in all complementary degrees. -/
theorem lowerPrismCochain_coboundary (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (ha : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) l.left a = 0)
    (hb : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) l.right b = 0) :
    cochainD (actualSmoothSingular x d n hn) l.pred (lowerPrismCochain x d n hn l a b) =
      absoluteIntegration x d n hn l.degree (filledLowerWedge x d n hn l a b) -
        lowerShuffleCochain x d n hn l a b := by
  apply SC28ComplexPairing.cochain_ext_simplex
  intro s
  unfold cochainD
  erw [SC28ComplexPairing.simplexValue_boundary (actualSmoothSingular x d n hn) l.pred]
  have h := universal_lower_prism_integral x d n hn l a b ha hb s
  rw [lowerCellEvaluation_diagonal x d n hn l a b s] at h
  have hp (t : (actualSmoothSingular x d n hn) _⦋l.pred⦌) :
      simplexValue (actualSmoothSingular x d n hn) l.pred (lowerPrismCochain x d n hn l a b) t =
        lowerPrismValue x d n hn l a b t := cochainOfValues_generator _ _ _ _
  have hs : simplexValue (actualSmoothSingular x d n hn) l.degree
      (lowerShuffleCochain x d n hn l a b) s =
        lowerCellEvaluation x d n hn l.degree l a b s (alexanderWhitneyDiagonal l.degree) :=
    cochainOfValues_generator _ _ _ _
  have hw := absoluteIntegration_generator x d n hn l.degree (filledLowerWedge x d n hn l a b) s
  calc
    _ = ∑ i : Fin (l.degree+1), (-1 : ℤ)^i.val • lowerPrismValue x d n hn l a b
        ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z : ℂ => (-1 : ℤ)^i.val • z) (hp _)
    _ = _ := h.symm
    _ = _ := (congrArg₂ (fun u v : ℂ => u-v) hw hs).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
