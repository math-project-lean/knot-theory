import SC24TopPrismIntegral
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

theorem topCellEvaluation_diagonal (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋4⦌) :
    topCellEvaluation x d n hn 4 p a b s (diagonal 4) =
      simplexIntegral x d n hn 4 s.val s.property (filledTopWedge x d n hn p a b) := by
  let c : Universal.Cell := (List.range 5).map (fun j => (j,j))
  have hc : Valid 4 4 c := by decide
  have hm (right : Bool) : cellMap 4 4 c hc right = 𝟙 ⦋4⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i <;> cases right <;> rfl
  change topCellEvaluation x d n hn 4 p a b s (simplex c) = _
  rw [topCellEvaluation_valid x d n hn 4 p a b s c hc]
  unfold realizeCell
  rw [hm false,hm true]
  simp only [op_id]
  erw [(actualSmoothSingular x d n hn).map_id]
  exact topPairIntegral_diagonal x d n hn p a b s

/-- The explicit cochain is integration over the same fixed universal
four-prism, on the original admissible degree-three chain object. -/
def prismCochain (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val)) : Cochain (actualSmoothSingular x d n hn) 3 :=
  cochainOfValues (actualSmoothSingular x d n hn) 3 (topPrismValue x d n hn p a b)

def shuffleCochain (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val)) : Cochain (actualSmoothSingular x d n hn) 4 :=
  cochainOfValues (actualSmoothSingular x d n hn) 4
    (fun s => topCellEvaluation x d n hn 4 p a b s (alexanderWhitneyDiagonal 4))

/-- The actual source wedge and the actual integral AW-shuffle chain
already differ by this explicit coboundary in all complementary degrees. -/
theorem prismCochain_coboundary (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (ha : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) p.val a = 0)
    (hb : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) (4-p.val) b = 0) :
    cochainD (actualSmoothSingular x d n hn) 3 (prismCochain x d n hn p a b) =
      absoluteIntegration x d n hn 4 (filledTopWedge x d n hn p a b) -
        shuffleCochain x d n hn p a b := by
  apply SC28ComplexPairing.cochain_ext_simplex
  intro s
  unfold cochainD
  erw [SC28ComplexPairing.simplexValue_boundary (actualSmoothSingular x d n hn) 3]
  have h := universal_top_prism_integral x d n hn p a b ha hb s
  rw [topCellEvaluation_diagonal x d n hn p a b s] at h
  have hp (t : (actualSmoothSingular x d n hn) _⦋3⦌) :
      simplexValue (actualSmoothSingular x d n hn) 3 (prismCochain x d n hn p a b) t =
        topPrismValue x d n hn p a b t := cochainOfValues_generator _ _ _ _
  have hs : simplexValue (actualSmoothSingular x d n hn) 4
      (shuffleCochain x d n hn p a b) s =
        topCellEvaluation x d n hn 4 p a b s (alexanderWhitneyDiagonal 4) :=
    cochainOfValues_generator _ _ _ _
  have hw := absoluteIntegration_generator x d n hn 4 (filledTopWedge x d n hn p a b) s
  calc
    _ = ∑ i : Fin 5, (-1 : ℤ)^i.val • topPrismValue x d n hn p a b
        ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z : ℂ => (-1 : ℤ)^i.val • z) (hp _)
    _ = _ := h.symm
    _ = _ := (congrArg₂ (fun u v : ℂ => u-v) hw hs).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
