import LeanVerify.Transitions
namespace LeanVerify
def inferx_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= inferx_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
