import LeanVerify.Security
namespace LeanVerify
theorem inferx_kit_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : inferx_kitMint st amt val = some st') :
    st'.totalSupply <= inferx_kitMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold inferx_kitMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem inferx_kit_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : inferx_kitMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold inferx_kitMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
